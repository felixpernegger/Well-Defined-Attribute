#!/usr/bin/env python3
"""Maintain `WellDefinedMathlib`, the mirror of Mathlib holding its well-definedness tags.

The tags that can first be stated in the Mathlib module `Mathlib.M` live in the mirror module
`WellDefinedMathlib.Mathlib.M` (file `WellDefinedMathlib/Mathlib/M.lean`), which imports
`Mathlib.M`, `WellDefinedMathlib.Core` and the mirrors of the nearest mirrored ancestors of
`Mathlib.M`. Only modules with tags are mirrored. The vendored libraries (`vendor/`:
`FormalConjecturesForMathlib`, `LiveLeanTriathlonSorry`) are mirrored the same way, under
`WellDefinedMathlib.FormalConjecturesForMathlib` and so on, and so are the core libraries `Init`
and `Std` (`WellDefinedMathlib.Init.Data.List.Basic`, …); a mirror of a core module imports
`WellDefined` instead of `WellDefinedMathlib.Core`. Tags of declarations from outside these live
in `WellDefinedMathlib.Core`, whose import block (the mirrors of the core modules) is generated
and whose rest is hand-written. `#well_defined_home` prints where a tag belongs.

A mirror module consists of
* the import block at the top, generated, except for `import all M` lines, added by hand where a
  checked tag needs a value that `M` does not expose (its check fails naming `M`);
* lines starting with `--|`: the *entry* of a tagged declaration of `Mathlib.M` (its signature
  and docstring), generated;
* everything else, written by hand. The tags of a declaration go below its entry; tags of
  operations declared elsewhere (e.g. `a / b` for a class declared in `Mathlib.M`) go below the
  heading `TAIL_HEADING` at the end.

To tag a declaration `Foo.bar` of `Mathlib.M`, write the line `--| def Foo.bar` and the tag below
it; `sync` completes the line to the signature and the docstring, and keeps them up to date. An
entry without hand-written lines is removed. Which declarations need a tag is reported by
`untagged`: a definition without a tag counts as always well defined, which is justified unless
it directly uses terms whose tag has conditions. A comment starting with `-- Questionable` must
have an entry in `Questionable/<library>.md` naming the declaration in backticks (or, outside an
entry, linking the mirror file).

Commands (run from anywhere; Lean runs one process at a time):
  add MODULE…   create the mirrors of the given modules, then `sync` (`sync --core` if they are
                all core modules)
  sync [--core] rewire the imports, build, dump, refresh the entries; with `--core`, only the
                mirror of core (no Mathlib, seconds)
  build         build the vendored libraries and the mirror one module at a time
  dump [--core] write the JSON dump of `scripts/MirrorDump.lean` (`MirrorDumpCore.lean`)
  check         report misplaced tags, stale imports, mirror modules without tags and
                questionable comments without an entry (from the last dumps)
  bump          after updating Mathlib or the toolchain: `sync` and `check`, reporting removed
                modules and the tagged declarations that no longer exist
  untagged [--core] [--last] [-v] [PREFIX…]
                the linter `linter.wellDefined.untagged` for the mirrored libraries: list their
                definitions without a tag that directly use terms whose tag has conditions (in
                the modules under a `PREFIX`; with `--core`, only core, without Mathlib; with
                `--last`, from the last report; `-v` lists the definitions). Uses the mirror as
                it is built (`build` first). Only these definitions need a tag: the others only
                use terms that are always well defined (`WellDefined.MirrorUntagged`)
"""

import json
import os
import re
import subprocess
import sys
import textwrap
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
MIRROR_DIR = REPO / "WellDefinedMathlib"
ROOT_FILE = REPO / "WellDefinedMathlib.lean"
CORE_FILE = MIRROR_DIR / "Core.lean"
QUESTIONABLE_DIR = REPO / "Questionable"


def toolchain_sources():
    """The sources of core (`Init`, `Std`, `Lean`) of the toolchain of the repository."""
    r = subprocess.run(["lean", "--print-prefix"], cwd=REPO, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit("`lean --print-prefix` failed: " + r.stderr)
    return Path(r.stdout.strip()) / "src" / "lean"


# The mirrored libraries, by root module name, with their source directories.
CORE_SOURCES = toolchain_sources()
SOURCES = {
    "Mathlib": REPO / ".lake" / "packages" / "mathlib",
    "FormalConjecturesForMathlib": REPO / "vendor",
    "LiveLeanTriathlonSorry": REPO / "vendor",
    "Init": CORE_SOURCES,
    "Std": CORE_SOURCES,
}
CORE_ROOTS = ("Init", "Std")
VENDORED_LIBS = ("FormalConjecturesForMathlib", "LiveLeanTriathlonSorry")
DUMP_FILE = REPO / ".lake" / "mirror_dump.json"
CORE_DUMP_FILE = REPO / ".lake" / "mirror_dump_core.json"
DUMP_SCRIPT = REPO / "scripts" / "MirrorDump.lean"
CORE_DUMP_SCRIPT = REPO / "scripts" / "MirrorDumpCore.lean"
UNTAGGED_FILE = REPO / ".lake" / "mirror_untagged.jsonl"
UNTAGGED_SCRIPT = REPO / "scripts" / "MirrorUntagged.lean"
CORE_UNTAGGED_SCRIPT = REPO / "scripts" / "MirrorUntaggedCore.lean"
UNTAGGED_TOOLS = "WellDefined.MirrorUntagged"

PREFIX = "WellDefinedMathlib."
ROOT_LIB = "WellDefinedMathlib"
CORE = "WellDefinedMathlib.Core"
LIBRARY = "WellDefined"
# The Lean side of the dump; not imported by `LIBRARY` (see `WellDefined.Mirror`).
TOOLS = "WellDefined.MirrorDump"
# Unmirrored modules whose declarations are tagged by hand in `WellDefinedMathlib.Core`
CORE_EXTRA_IMPORTS = ["Batteries.Data.List.Basic"]
GEN = "--|"
TAIL_HEADING = "/-! ## Tags of operations not declared in this module -/"
DOC_LINES = 8
WIDTH = 100


# Module names and paths. Internally, module names are written without `«»` (`Geometry.2d`);
# `quote` adds them where Lean reads the name (`Geometry.«2d»`).

IDENT_RE = re.compile(r"[^\W\d][\w'!?]*$")


def quote(mod):
    return ".".join(c if IDENT_RE.match(c) else f"«{c}»" for c in mod.split("."))


def unquote(mod):
    return mod.replace("«", "").replace("»", "")


def mirror_of(mod):
    return PREFIX + mod


def mirrored(mirror_mod):
    return mirror_mod[len(PREFIX):]


def is_core(mod):
    """Whether `mod` is a module of core (`Init` or `Std`)."""
    return mod.split(".")[0] in CORE_ROOTS


def library_of(mod):
    """The mirrored library of `mod`, as named in `Questionable/` (`Core` for core)."""
    return "Core" if is_core(mod) else mod.split(".")[0]


def mirror_path(mod):
    """The file of the mirror of the module `mod`."""
    return MIRROR_DIR.parent / (mirror_of(mod).replace(".", "/") + ".lean")


def source_path(mod):
    """The source file of a module of a mirrored library, if it is one."""
    src = SOURCES.get(mod.split(".")[0])
    return src / (mod.replace(".", "/") + ".lean") if src else None


def is_mirrorable(mod):
    path = source_path(mod)
    return path is not None and path.exists()


def vendored_modules(lib):
    src = SOURCES[lib]
    return [".".join(p.relative_to(src).with_suffix("").parts)
            for p in sorted((src / lib).rglob("*.lean"))] + [lib]


def mirrored_modules():
    """The modules that have a mirror."""
    mods = []
    for p in sorted(MIRROR_DIR.rglob("*.lean")):
        mod = ".".join(p.relative_to(MIRROR_DIR.parent).with_suffix("").parts)
        if mod != CORE:
            mods.append(mirrored(mod))
    return mods


# The Mathlib import graph, parsed from the sources (the dump has the exact one, used by `check`)

IMPORT_RE = re.compile(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)")


def parse_imports(mod):
    """The modules imported by the module `mod` of a mirrored library, read from its header."""
    imports = []
    in_comment = False
    for line in source_path(mod).read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if in_comment:
            in_comment = "-/" not in s
            continue
        if s.startswith("/-") and not s.startswith("/-!"):
            in_comment = "-/" not in s[2:]
            continue
        # A line may end in a comment (`module  -- shake: keep-all`).
        s = s.split("--", 1)[0].strip()
        if not s or s in ("module", "prelude"):
            continue
        m = IMPORT_RE.match(s)
        if not m:
            break
        imports.append(unquote(m.group(1)))
    return imports


class Graph:
    """Import graph of the mirrored libraries (other modules are leaves)."""

    def __init__(self, imports=None):
        self.imports = imports  # from a dump, or `None` to parse the sources
        self.direct = {}
        self.closure = {}

    def direct_imports(self, mod):
        if mod not in self.direct:
            if self.imports is not None:
                self.direct[mod] = self.imports.get(mod, [])
            elif is_mirrorable(mod):
                self.direct[mod] = parse_imports(mod)
            else:
                self.direct[mod] = []
        return self.direct[mod]

    def ancestors(self, mod):
        """The modules imported by `mod`, transitively, without `mod`."""
        if mod not in self.closure:
            result = set()
            todo = list(self.direct_imports(mod))
            while todo:
                m = todo.pop()
                if m in result:
                    continue
                result.add(m)
                if m in self.closure:
                    result |= self.closure[m]
                else:
                    todo.extend(self.direct_imports(m))
            self.closure[mod] = result
        return self.closure[mod]


def nearest_mirrored_ancestors(graph, mod, mods):
    """The mirrored strict ancestors of `mod` that are not ancestors of another such one."""
    anc = [m for m in mods if m != mod and m in graph.ancestors(mod)]
    return sorted(a for a in anc if not any(a in graph.ancestors(b) for b in anc if b != a))


def expected_imports(graph, mod, mods):
    """A mirror of a core module imports `WellDefined` and the nearest mirrors of core modules;
    any other mirror imports `WellDefinedMathlib.Core` (and so every mirror of a core module)."""
    if is_core(mod):
        core = [m for m in mods if is_core(m)]
        return [mod, LIBRARY] + [mirror_of(a) for a in nearest_mirrored_ancestors(graph, mod, core)]
    rest = [m for m in mods if not is_core(m)]
    return [mod, CORE] + [mirror_of(a) for a in nearest_mirrored_ancestors(graph, mod, rest)]


def core_imports(mods):
    """The generated import block of `WellDefinedMathlib.Core`."""
    return [LIBRARY] + CORE_EXTRA_IMPORTS + [mirror_of(m) for m in mods if is_core(m)]


def topological(graph, mods):
    """`mods`, each after its mirrored ancestors."""
    return sorted(mods, key=lambda m: len([a for a in mods if a in graph.ancestors(m)]))


# Files

HEADER_IMPORT_RE = re.compile(r"^(?:public )?import (all )?(\S+)$")


def split_imports(text):
    """The import block of a module (`module`, then `public import` lines and the `import all`
    lines) as module names, without the `import all`, and the rest of the file."""
    lines = text.split("\n")
    i = 2 if lines[:2] == ["module", ""] else 0
    imports = []
    while i < len(lines) and (m := HEADER_IMPORT_RE.match(lines[i])):
        if not m.group(1):
            imports.append(unquote(m.group(2)))
        i += 1
    return imports, "\n".join(lines[i:])


def import_alls(text):
    """The modules imported with `import all` in the import block of `text`. They are kept by
    `sync`: a mirror only has them where a checked tag needs a value its module does not expose
    (the check fails naming the module), so they are added by hand."""
    lines = text.split("\n")
    i = 2 if lines[:2] == ["module", ""] else 0
    out = []
    while i < len(lines) and (m := HEADER_IMPORT_RE.match(lines[i])):
        if m.group(1):
            out.append(unquote(m.group(2)))
        i += 1
    return out


def with_imports(imports, rest, import_all=()):
    """A module with the import block `imports` (public imports), the modules `import_all` imported
    with `import all` (after the first import), and `rest`."""
    block = [f"public import {quote(m)}" for m in imports]
    block[1:1] = [f"import all {quote(m)}" for m in import_all]
    return "module\n\n" + "".join(l + "\n" for l in block) + rest


def write_if_changed(path, text):
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return True


def about(mod):
    """The text of the module docstring of the mirror of `mod`."""
    return textwrap.fill(
        f"The tags that can first be stated in `{mod}` (see `scripts/mirror.py`). The imports and "
        "the `--|` lines (the signature and the docstring of the declaration tagged below them) "
        "are generated; everything else is written by hand.", WIDTH)


def skeleton(mod):
    return f"""
/-!
# Well-definedness tags for `{mod}`

{about(mod)}
-/

@[expose] public section

open WellDefined

{TAIL_HEADING}
"""


def write_root(mods):
    imports = [CORE] + [mirror_of(m) for m in mods if not is_core(m)]
    rest = """
/-!
# Well-definedness tags for Mathlib

Generated by `scripts/mirror.py`: imports `WellDefinedMathlib.Core` (with the mirror of
core) and every module of the mirror of Mathlib.
-/
"""
    write_if_changed(ROOT_FILE, with_imports(imports, rest))


# The entries of the tagged declarations

def doc_lines(doc):
    """The docstring `doc` wrapped to fit after `--|   `: the lines of a paragraph or list item
    are joined, code blocks and blank lines are kept."""
    width = WIDTH - len(GEN) - 3
    out, par, code = [], [], False

    def flush():
        out.extend(textwrap.wrap(" ".join(par), width))
        par.clear()

    for line in doc.strip().split("\n"):
        s = line.strip()
        if s.startswith("```"):
            flush()
            out.append(line)
            code = not code
        elif code:
            out.append(line)
        elif not s:
            flush()
            out.append("")
        else:
            if s[0] in "*-#|" or re.match(r"\d+\.", s):
                flush()
            par.append(s)
    flush()
    return out


def generated_lines(decl):
    """The `--|` lines of the entry of `decl`: `--| kind signature`, then indented lines (the
    rest of the signature and the docstring)."""
    sig = decl["signature"].split("\n")
    lines = [f"{GEN} {decl['kind']} {sig[0]}"] + [f"{GEN}  {s}" for s in sig[1:]]
    if decl["kind"] != "instance" and decl["doc"]:
        doc = doc_lines(decl["doc"])
        if len(doc) > DOC_LINES:
            doc = doc[:DOC_LINES - 1] + ["…"]
        lines += [f"{GEN}   {d}".rstrip() for d in doc]
    return lines


KINDS = ("def", "abbrev", "opaque", "instance")


def entry_name(line):
    """The declaration whose entry starts with `line`, if it starts one (only these lines are
    not indented after `--| `). The line may be a stub, `--| def Foo.bar`."""
    if not line.startswith(GEN + " ") or line[len(GEN) + 1:len(GEN) + 2] in ("", " "):
        return None
    words = line[len(GEN) + 1:].split()
    if words[0] == "REMOVED" and ": " in line:
        words = line.split(": ", 1)[1].split()
    if len(words) < 2 or words[0] not in KINDS:
        return None
    # without the universe parameters `.{u}` and the `«»` of escaped names (`«inferInstanceAs»`)
    return unquote(re.sub(r"\.\{.*$", "", words[1]))


def parse_body(body):
    """Split the part of a mirror module below its imports into the text before the first entry,
    the entries (name, generated lines, hand-written lines) and the rest (from `TAIL_HEADING`)."""
    lines = body.split("\n")
    tail_at = next((i for i, l in enumerate(lines) if l.strip() == TAIL_HEADING), len(lines))
    tail = lines[tail_at:]
    pre = []
    entries = []
    for line in lines[:tail_at]:
        name = entry_name(line)
        if name:
            entries.append((name, [line], []))
        elif not entries:
            pre.append(line)
        elif line.startswith(GEN) and not entries[-1][2]:
            entries[-1][1].append(line)
        else:
            entries[-1][2].append(line)
    return pre, entries, tail


def trim(lines):
    while lines and not lines[-1].strip():
        lines = lines[:-1]
    while lines and not lines[0].strip():
        lines = lines[1:]
    return lines


def refresh_entries(text, decls):
    """`text` with the generated lines of its entries replaced by those of `decls` (the
    declarations of the mirrored module), in the order of `text`. An entry without hand-written
    lines is dropped; an entry whose declaration is not in `decls` is kept, marked `REMOVED`.
    Returns the new text and the names of the declarations marked `REMOVED` now."""
    imports, body = split_imports(text)
    pre, entries, tail = parse_body(body)
    by_name = {d["name"]: d for d in decls}
    out = trim(pre) + [""]
    removed = []
    for name, gen, own in entries:
        own = trim(own)
        if not own:
            continue  # nothing hand-written to keep
        if name in by_name:
            out += generated_lines(by_name[name])
        elif gen[0].startswith(f"{GEN} REMOVED"):
            out += gen
        else:
            removed.append(name)
            out += [f"{GEN} REMOVED in this version: {gen[0][len(GEN) + 1:]}"] + gen[1:]
        out += own + [""]
    if not tail:
        tail = [TAIL_HEADING, ""]
    out += tail
    return with_imports(imports, "\n" + "\n".join(out), import_alls(text)), removed


# Lean

def run(cmd, env=None):
    print("$", " ".join(cmd), flush=True)
    return subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)


def up_to_date(target):
    return run(["lake", "build", "--no-build", target]).returncode == 0


STALE_RE = re.compile(r"^✖ \[\d+/\d+\] Building (\S+)$", re.MULTILINE)


def stale_targets(target):
    """The modules that `lake build target` would rebuild first (one `--no-build` run, a few
    seconds), or `None` if it is up to date. Modules importing them are out of date as well."""
    r = run(["lake", "build", "--no-build", target])
    if r.returncode == 0:
        return None
    stale = {unquote(m) for m in STALE_RE.findall(r.stdout + r.stderr)}
    # Out of date, but no module recognised in Lake's output (its format changed?): a name that is
    # no mirror, so that the caller checks every mirror one at a time instead of building the
    # library in parallel.
    return stale or {"<unrecognised>"}


def build_vendored(graph, lib):
    """Build the vendored library `lib` one module at a time. Returns the modules that failed."""
    failed = set()
    if up_to_date(lib):
        return failed
    mods = vendored_modules(lib)
    for mod in sorted(mods, key=lambda m: len([a for a in mods if a in graph.ancestors(m)])):
        if any(a in failed for a in graph.direct_imports(mod)):
            failed.add(mod)
            continue
        r = run(["lake", "build", quote(mod)])
        if r.returncode != 0:
            print(r.stdout[-6000:] + r.stderr[-2000:])
            failed.add(mod)
    return failed


def build(graph, mods, core_only=False):
    """Build the vendored library and the out-of-date modules of the mirror one at a time (with
    `core_only`, only the mirror of core): the mirrors of core modules, `WellDefinedMathlib.Core`,
    the other mirrors. A plain `lake build` would compile mirrors in parallel, each loading a part
    of Mathlib. Returns the modules that failed."""
    core = [m for m in mods if is_core(m)]
    failed = set()
    root = CORE if core_only else ROOT_LIB
    if not core_only:
        for lib in VENDORED_LIBS:
            failed = build_vendored(graph, lib)
            if failed:
                sys.exit(f"{lib} does not build: " + ", ".join(sorted(failed)))
    r = run(["lake", "build", LIBRARY])
    if r.returncode != 0:
        print(r.stdout[-4000:] + r.stderr[-2000:])
        sys.exit(f"{LIBRARY} does not build")
    stale = stale_targets(root)
    if stale is None:
        return failed
    rest = [] if core_only else topological(graph, [m for m in mods if not is_core(m)])
    order = topological(graph, core) + [None] + rest
    targets = {CORE if m is None else mirror_of(m) for m in order}
    if not stale <= targets | {root}:
        stale = targets  # something else is out of date: check every mirror
    # A mirror is out of date if it is stale or imports an out-of-date mirror.
    todo = set()
    for mod in order:
        target = CORE if mod is None else mirror_of(mod)
        imports = ([mirror_of(m) for m in core] if mod is None
                   else expected_imports(graph, mod, mods)[1:])
        if target in stale or any(i in todo for i in imports):
            todo.add(target)
    for mod in order:
        target = CORE if mod is None else mirror_of(mod)
        if target not in todo:
            continue
        if mod is not None and any(mirrored(m) in failed
                                   for m in expected_imports(graph, mod, mods)[2:]):
            print(f"  skipped (an import failed): {target}")
            failed.add(mod)
            continue
        r = run(["lake", "build", quote(target)])
        if r.returncode != 0:
            print(r.stdout[-4000:] + r.stderr[-2000:])
            if mod is None:
                sys.exit(f"{CORE} does not build")
            failed.add(mod)
    if not failed and not core_only:
        r = run(["lake", "build", ROOT_LIB])
        if r.returncode != 0:
            print(r.stdout[-4000:] + r.stderr[-2000:])
            sys.exit(f"{ROOT_LIB} does not build")
    return failed


def dump(mods, core_only=False):
    """Dump `mods` (with `core_only`, only the mirror of core, without Mathlib)."""
    if core_only:
        mods = [m for m in mods if is_core(m)]
    out, script = (CORE_DUMP_FILE, CORE_DUMP_SCRIPT) if core_only else (DUMP_FILE, DUMP_SCRIPT)
    r = run(["lake", "build", LIBRARY, TOOLS])
    if r.returncode != 0:
        print(r.stdout[-4000:] + r.stderr[-2000:])
        sys.exit(f"{LIBRARY} does not build")
    env = dict(os.environ, WD_MIRROR_MODULES=" ".join(mods), WD_MIRROR_OUT=str(out))
    r = run(["lake", "env", "lean", str(script.relative_to(REPO))], env)
    if r.returncode != 0:
        print(r.stdout[-4000:] + r.stderr[-2000:])
        sys.exit("the dump failed")
    return load_dump()


def read_dump(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    data["modules"] = {unquote(m): [unquote(i) for i in imps]
                       for m, imps in data["modules"].items()}
    data["decls"] = {unquote(m): d for m, d in data["decls"].items()}
    data["mirror"] = {unquote(m): [dict(t, homes=[unquote(h) for h in t["homes"]]) for t in tags]
                      for m, tags in data["mirror"].items()}
    return data


def load_dump():
    """The last dump; a newer dump of the mirror of core replaces its part of the full dump."""
    full = read_dump(DUMP_FILE) if DUMP_FILE.exists() else None
    core = read_dump(CORE_DUMP_FILE) if CORE_DUMP_FILE.exists() else None
    if full is None and core is None:
        sys.exit(f"no dump at {DUMP_FILE}; run `sync` or `dump` first")
    if full is None:
        return core
    if core is None or CORE_DUMP_FILE.stat().st_mtime < DUMP_FILE.stat().st_mtime:
        return full
    full["modules"].update(core["modules"])
    full["decls"].update(core["decls"])
    full["mirror"] = {m: t for m, t in full["mirror"].items()
                      if not (m == CORE or is_core(mirrored(m)))}
    full["mirror"].update({m: t for m, t in core["mirror"].items()
                           if m == CORE or is_core(mirrored(m))})
    return full


# Commands

def existing_and_orphans():
    mods = mirrored_modules()
    orphans = [m for m in mods if not is_mirrorable(m)]
    return [m for m in mods if m not in orphans], orphans


def cmd_sync(core_only=False):
    """Returns the tagged declarations of each module that no longer exist, and the orphans.
    With `core_only`, only the mirror of core is synced."""
    mods, orphans = existing_and_orphans()
    for m in orphans:
        print(f"ORPHAN: {m} no longer exists in {m.split('.')[0]}; move the tags of "
              f"{mirror_path(m).relative_to(REPO)} and delete it")
    graph = Graph()
    for mod in mods:
        if core_only and not is_core(mod):
            continue
        path = mirror_path(mod)
        text = path.read_text(encoding="utf-8")
        _, rest = split_imports(text)
        if write_if_changed(path, with_imports(expected_imports(graph, mod, mods), rest,
                                               import_alls(text))):
            print(f"rewired the imports of {path.relative_to(REPO)}")
    _, rest = split_imports(CORE_FILE.read_text(encoding="utf-8"))
    if write_if_changed(CORE_FILE, with_imports(core_imports(mods), rest)):
        print(f"rewired the imports of {CORE_FILE.relative_to(REPO)}")
    write_root(mods)
    failed = build(graph, mods, core_only)
    if failed:
        sys.exit("the mirror does not build: " + ", ".join(sorted(failed)))
    data = dump(mods, core_only)
    # The entries of core come from the dump without Mathlib, whose notation (`ℕ` for `Nat`)
    # would otherwise change them back and forth between `sync` and `sync --core`.
    core_data = data if core_only else dump(mods, True)
    changes = {}
    for mod in mods:
        if core_only and not is_core(mod):
            continue
        path = mirror_path(mod)
        decls = (core_data if is_core(mod) else data)["decls"].get(mod, [])
        text, removed = refresh_entries(path.read_text(encoding="utf-8"), decls)
        write_if_changed(path, text)
        changes[mod] = removed
    return changes, orphans


def cmd_add(new):
    for mod in new:
        if not is_mirrorable(mod):
            sys.exit(f"{mod} is not a module of " + " or ".join(SOURCES))
        path = mirror_path(mod)
        if path.exists():
            print(f"{path.relative_to(REPO)} exists")
            continue
        write_if_changed(path, with_imports([mod, LIBRARY if is_core(mod) else CORE],
                                            skeleton(mod)))
        print(f"created {path.relative_to(REPO)}")
    cmd_sync(core_only=all(is_core(m) for m in new))


def questionable_problems(mods):
    """The `-- Questionable` comments of the mirror without an entry in `Questionable/`."""
    problems = []
    for mod in mods:
        path = mirror_path(mod)
        md = QUESTIONABLE_DIR / f"{library_of(mod)}.md"
        text = md.read_text(encoding="utf-8") if md.exists() else ""
        # Entries link the file relative to `Questionable/`, i.e. as `../WellDefinedMathlib/…`.
        rel = str(path.relative_to(REPO))
        _, body = split_imports(path.read_text(encoding="utf-8"))
        pre, entries, tail = parse_body(body)
        located = [(None, l) for l in pre + tail] + [(n, l) for n, _, own in entries for l in own]
        for name, line in located:
            if not line.strip().startswith("-- Questionable"):
                continue
            if name is not None and f"`{name}`" not in text:
                problems.append(f"QUESTIONABLE without an entry in {md.relative_to(REPO)}: "
                                f"`{name}` ({rel})")
            elif name is None and rel not in text:
                problems.append(f"QUESTIONABLE without an entry in {md.relative_to(REPO)}: "
                                f"a comment of {rel} outside of an entry")
    return problems


def cmd_check():
    data = load_dump()
    mods, orphans = existing_and_orphans()
    graph = Graph(data["modules"])
    problems = 0
    for m in orphans:
        print(f"ORPHAN: {mirror_path(m).relative_to(REPO)} mirrors a module that no longer exists")
        problems += 1
    for mirror_mod, tags in sorted(data["mirror"].items()):
        if mirror_mod == ROOT_LIB:
            continue
        for t in tags:
            if mirror_mod not in t["homes"]:
                print(f"MISPLACED in {mirror_mod}: the tag of `{t['pattern']}` belongs in "
                      + " or ".join(t["homes"]))
                problems += 1
    for mod in mods:
        text = mirror_path(mod).read_text(encoding="utf-8")
        _, rest = split_imports(text)
        expected = with_imports(expected_imports(graph, mod, mods), rest, import_alls(text))
        if mod in data["modules"] and text != expected:
            print(f"STALE IMPORTS: {mirror_path(mod).relative_to(REPO)} (run `sync`)")
            problems += 1
        if mirror_of(mod) not in data["mirror"]:
            print(f"NOT DUMPED: {mirror_path(mod).relative_to(REPO)} (run `sync`)")
            problems += 1
        elif not data["mirror"][mirror_of(mod)]:
            print(f"NO TAGS: {mirror_path(mod).relative_to(REPO)} (delete it and run `sync`)")
            problems += 1
    text = CORE_FILE.read_text(encoding="utf-8")
    if text != with_imports(core_imports(mods), split_imports(text)[1]):
        print(f"STALE IMPORTS: {CORE_FILE.relative_to(REPO)} (run `sync`)")
        problems += 1
    for p in questionable_problems(mods):
        print(p)
        problems += 1
    tags = [t for mirror_mod, ts in data["mirror"].items() if mirror_mod != ROOT_LIB for t in ts]
    print(f"{len(mods)} mirror modules, {len(tags)} tags "
          f"({sum(1 for t in tags if t['total'])} without conditions), {problems} problems")
    return problems


def cmd_untagged(prefixes, core_only=False, last=False, verbose=False):
    """Report the untagged definitions of the mirrored libraries that directly use terms with
    conditions (see `WellDefined.MirrorUntagged`), in the modules under `prefixes` (all, if
    empty). With `last`, from the last report instead of a new one."""
    if not last:
        r = run(["lake", "build", LIBRARY, UNTAGGED_TOOLS])
        if r.returncode != 0:
            print(r.stdout[-4000:] + r.stderr[-2000:])
            sys.exit(f"{LIBRARY} does not build")
        script = CORE_UNTAGGED_SCRIPT if core_only else UNTAGGED_SCRIPT
        env = dict(os.environ, WD_UNTAGGED_OUT=str(UNTAGGED_FILE),
                   WD_UNTAGGED_PREFIXES=" ".join(prefixes))
        r = run(["lake", "env", "lean", str(script.relative_to(REPO))], env)
        if r.returncode != 0:
            print(r.stdout[-4000:] + r.stderr[-2000:])
            print("the report failed; what was found before is kept")
    if not UNTAGGED_FILE.exists():
        sys.exit(f"no report at {UNTAGGED_FILE}; run `untagged` first")
    lines = [json.loads(l) for l in UNTAGGED_FILE.read_text(encoding="utf-8").splitlines() if l]
    looked = next((l["done"] for l in lines if "done" in l), None)
    mods = [l for l in lines if "module" in l and
            (not prefixes or any(l["module"] == p or l["module"].startswith(p + ".")
                                 for p in prefixes))]
    decls = [d for m in mods for d in m["decls"]]
    flagged = [d for d in decls if "error" not in d]
    errors = [d for d in decls if "error" in d]
    of = "" if looked is None or last else f" of {looked} looked at"
    print(f"{len(flagged)} untagged definitions{of} use terms with conditions, in "
          f"{sum(1 for m in mods if any('error' not in d for d in m['decls']))} modules"
          + (f"; {len(errors)} could not be collected" if errors else "")
          + ("" if looked is not None else " (the report is incomplete)"))
    heads = {}
    for d in flagged:
        for h in d["heads"]:
            heads[h] = heads.get(h, 0) + 1
    if heads:
        print("the heads of these terms (definitions using them):")
        for h, n in sorted(heads.items(), key=lambda x: (-x[1], x[0]))[:None if verbose else 25]:
            print(f"  {n:6}  {h}")
    for m in sorted(mods, key=lambda m: (-len(m["decls"]), m["module"])):
        print(f"{len(m['decls']):6}  {m['module']}")
        if not (verbose or prefixes):
            continue
        for d in m["decls"]:
            if "error" in d:
                print(f"          {d['kind']} {d['name']}: could not be collected ({d['error']})")
                continue
            more = f" (+{d['nterms'] - len(d['terms'])})" if d["nterms"] > len(d["terms"]) else ""
            terms = "; ".join(" ".join(t.split()) for t in d["terms"])
            print(f"          {d['kind']} {d['name']}: {terms}{more}")
    return len(flagged)


def cmd_bump():
    changes, orphans = cmd_sync()
    for mod, removed in changes.items():
        for n in removed:
            print(f"REMOVED: `{n}` is no longer declared in {mod}; move or delete its tags in "
                  f"{mirror_path(mod).relative_to(REPO)}")
    return cmd_check() + sum(len(r) for r in changes.values())


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    cmd, args = argv[0], argv[1:]
    if cmd == "add" and args:
        cmd_add(args)
    elif cmd == "sync":
        cmd_sync("--core" in args)
    elif cmd == "build":
        mods, _ = existing_and_orphans()
        if build(Graph(), mods):
            return 1
    elif cmd == "dump":
        dump(existing_and_orphans()[0], "--core" in args)
    elif cmd == "check":
        return 1 if cmd_check() else 0
    elif cmd == "bump":
        return 1 if cmd_bump() else 0
    elif cmd == "untagged":
        flags = ("--core", "--last", "-v")
        cmd_untagged([unquote(a) for a in args if a not in flags], "--core" in args,
                     "--last" in args, "-v" in args)
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
