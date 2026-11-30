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
* lines starting with `--|`: a review checklist of the declarations of `Mathlib.M` (signature
  and docstring), generated;
* everything else, edited by hand. A tag for a declaration goes below its checklist entry; tags
  of operations declared elsewhere (e.g. `a / b` for a class declared in `Mathlib.M`) go below
  the heading `TAIL_HEADING` at the end.

A checklist entry counts as reviewed if a tag of the mirror mentions it (`if []` marks it as total),
or if one of its hand-written lines is `-- total` (reviewed, no junk value) or starts with
`-- skip:` (out of scope, with a reason). A comment starting with `-- Questionable` must have an
entry in `Questionable/<library>.md` naming the declaration in backticks (or, outside a
checklist entry, linking the mirror file).

Commands (run from anywhere; Lean runs one process at a time):
  add MODULE…   create the mirrors of the given modules, then `sync` (`sync --core` if they are
                all core modules)
  sync [--core] rewire the imports, build, dump, refresh the checklists; with `--core`, only the
                mirror of core (no Mathlib, seconds)
  build         build the vendored library and the mirror one module at a time
  dump [--core] write the JSON dump of `scripts/MirrorDump.lean` (`MirrorDumpCore.lean`)
  check [-v]    report misplaced tags, stale imports, questionable comments without an entry and
                review coverage (from the last dumps)
  triage [PREFIX]
                list the unreviewed declarations of the mirrored modules (under `PREFIX`),
                most likely junk first, with their signals
  bump          after updating Mathlib or the toolchain: `sync` and `check`, reporting removed
                modules and declarations and new declarations
  untagged [--core] [--last] [-v] [PREFIX…]
                the linter `linter.wellDefined.untagged` for the mirrored libraries: list their
                definitions without a tag that directly use terms whose tag has conditions (in
                the modules under a `PREFIX`; with `--core`, only core, without Mathlib; with
                `--last`, from the last report; `-v` lists the definitions). Uses the mirror as
                it is built (`build` first). Only these definitions need a tag: the others only
                use terms that are always well defined (`WellDefined.MirrorUntagged`)
  scan          write the scan of all of Mathlib (`scripts/MirrorScan.lean`): each definition
                with its uses in Mathlib's statements, junk lemmas and signals (~10 min)
  usage ROOT    count the definitions used by the statements of the formal-conjectures checkout
                `ROOT` (`scripts/StatementUsage.lean`, ~7 min), into `USAGE_FILE`
  plan [--next K]
                rank the modules of Mathlib for tagging (from the scan and the usage counts) and
                write `Priority.md`; with `--next K`, only print the first K unmirrored ones

Which modules to tag: a definition of Mathlib returning data is a *candidate* if formal-conjectures
uses it in `MIN_STATEMENTS` statements, or it has a junk lemma (`¬p → f x = 0`, see
`WellDefined.MirrorScan`) and `MIN_USES_JUNK` uses in Mathlib's statements, or it has a triage
signal and `MIN_USES_SIGNAL` uses. Modules are ranked by the weights of their candidates
(`candidate_weight`); `plan --next 15` gives the next batch for `add`.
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
VENDORED = "FormalConjecturesForMathlib"  # the one whose statements `usage` and `plan` count
VENDORED_LIBS = (VENDORED, "LiveLeanTriathlonSorry")
DUMP_FILE = REPO / ".lake" / "wd_mirror_new.json"
CORE_DUMP_FILE = REPO / ".lake" / "wd_mirror_new_core.json"
DUMP_SCRIPT = REPO / "scripts" / "MirrorDump.lean"
CORE_DUMP_SCRIPT = REPO / "scripts" / "MirrorDumpCore.lean"
# The scan does not depend on the tags (the old design wrote the same file).
SCAN_FILE = REPO / ".lake" / "wd_scan.json"
SCAN_SCRIPT = REPO / "scripts" / "MirrorScan.lean"
UNTAGGED_FILE = REPO / ".lake" / "wd_untagged.jsonl"
UNTAGGED_SCRIPT = REPO / "scripts" / "MirrorUntagged.lean"
CORE_UNTAGGED_SCRIPT = REPO / "scripts" / "MirrorUntaggedCore.lean"
UNTAGGED_TOOLS = "WellDefined.MirrorUntagged"
USAGE_SCRIPT = REPO / "scripts" / "StatementUsage.lean"
USAGE_FILE = REPO / "scripts" / "data" / "statement_usage.tsv"
THEOREMS_FILE = REPO / "scripts" / "data" / "statement_theorems.tsv"
USAGE_ROOT = "FormalConjectures"
PRIORITY_FILE = REPO / "Priority.md"

PREFIX = "WellDefinedMathlib."
ROOT_LIB = "WellDefinedMathlib"
CORE = "WellDefinedMathlib.Core"
LIBRARY = "WellDefined"
# The Lean side of the dump and the scan; not imported by `LIBRARY` (see `WellDefined.Mirror`).
TOOLS = "WellDefined.MirrorScan"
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


def skeleton(mod):
    about = textwrap.fill(
        f"Mirror of `{mod}` (see `scripts/mirror.py`). The imports and the `--|` lines (a "
        f"checklist of the declarations of `{mod}`) are generated; everything else is edited by "
        "hand. A tag goes below the checklist entry of its head.", WIDTH)
    return f"""
/-!
# Well-definedness tags for `{mod}`

{about}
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


# The checklist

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
    """The `--|` lines of the checklist entry of `decl`: `--| kind signature`, then indented
    lines (the rest of the signature and the docstring)."""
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
    """The declaration whose checklist entry starts with `line`, if it starts one (only these
    lines are not indented after `--| `)."""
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
    """Split the part of a mirror module below its imports into the text before the checklist,
    the checklist entries (name, generated lines, hand-written lines) and the rest."""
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


def refresh_checklist(text, decls):
    """`text` with its checklist entries replaced by those of `decls`, keeping the hand-written
    lines of each entry. Returns the new text and the names of added and removed declarations."""
    imports, body = split_imports(text)
    pre, entries, tail = parse_body(body)
    old = {name: (gen, own) for name, gen, own in entries}
    names = {d["name"] for d in decls}
    out = trim(pre) + [""]
    added = []
    for d in decls:
        out += generated_lines(d)
        if d["name"] in old:
            own = trim(old[d["name"]][1])
        else:
            own = []
            added.append(d["name"])
        out += own + [""]
    removed = []
    for name, (gen, own) in old.items():
        if name in names:
            continue
        own = trim(own)
        if not gen[0].startswith(f"{GEN} REMOVED"):
            removed.append(name)
        if not own:
            continue  # nothing hand-written to keep
        if gen[0].startswith(f"{GEN} REMOVED"):
            out += gen
        else:
            out += [f"{GEN} REMOVED in this version: {gen[0][len(GEN) + 1:]}"]
        out += own + [""]
    if not tail:
        tail = [TAIL_HEADING, ""]
    out += tail
    return (with_imports(imports, "\n" + "\n".join(out), import_alls(text)), added,
            removed)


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
    """Returns the added and removed declarations of each module, and the orphans. With
    `core_only`, only the mirror of core is synced."""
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
    # The checklists of core come from the dump without Mathlib, whose notation (`ℕ` for `Nat`)
    # would otherwise change them back and forth between `sync` and `sync --core`.
    core_data = data if core_only else dump(mods, True)
    changes = {}
    for mod in mods:
        if core_only and not is_core(mod):
            continue
        path = mirror_path(mod)
        decls = (core_data if is_core(mod) else data)["decls"].get(mod, [])
        text, added, removed = refresh_checklist(path.read_text(encoding="utf-8"), decls)
        write_if_changed(path, text)
        changes[mod] = (added, removed)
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


MARKER_TOTAL = "-- total"
MARKER_SKIP = "-- skip:"


def markers(mod):
    """The declarations of the checklist of the mirror of `mod` marked `-- total` or
    `-- skip: …`, as a map to `"total"` or `"skip"`."""
    _, body = split_imports(mirror_path(mod).read_text(encoding="utf-8"))
    _, entries, _ = parse_body(body)
    out = {}
    for name, _, own in entries:
        for line in own:
            s = line.strip()
            if s == MARKER_TOTAL:
                out[name] = "total"
            elif s.startswith(MARKER_SKIP):
                out[name] = "skip"
    return out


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
                                f"a comment of {rel} outside of the checklist")
    return problems


def tagged_decls(data):
    """For each constant mentioned by a tag of the mirror, whether each such tag is total."""
    tagged = {}
    for tags in data["mirror"].values():
        for t in tags:
            for c in t["mentions"]:
                tagged.setdefault(c, []).append(t["total"])
    return tagged


def cmd_check(verbose):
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
    text = CORE_FILE.read_text(encoding="utf-8")
    if text != with_imports(core_imports(mods), split_imports(text)[1]):
        print(f"STALE IMPORTS: {CORE_FILE.relative_to(REPO)} (run `sync`)")
        problems += 1
    for p in questionable_problems(mods):
        print(p)
        problems += 1
    # Coverage: a declaration is reviewed if it occurs in the pattern of a tag of the mirror or is
    # marked `-- total` or `-- skip: …` in the checklist.
    tagged = tagged_decls(data)
    print(f"\n{'module':60} {'defs':>5} {'conds':>6} {'total':>6} {'skip':>5} {'open':>5}")
    for mod in mods:
        if mod not in data["decls"]:
            print(f"{mod:60} (not dumped yet; run `sync`)")
            continue
        marked = markers(mod)
        decls = [d for d in data["decls"][mod] if d["kind"] != "instance"]
        conds = [d for d in decls if d["name"] in tagged and not all(tagged[d["name"]])]
        total = [d for d in decls if d not in conds and (
            d["name"] in tagged or marked.get(d["name"]) == "total")]
        skip = [d for d in decls if d not in conds and d not in total and d["name"] in marked]
        todo = [d for d in decls if d["name"] not in tagged and d["name"] not in marked]
        print(f"{mod:60} {len(decls):5} {len(conds):6} {len(total):6} {len(skip):5} "
              f"{len(todo):5}")
        if verbose:
            for d in todo:
                print(f"    {d['name']}")
    if SCAN_FILE.exists() and USAGE_FILE.exists():
        cands = candidates(load_scan(), load_usage()[0])
        status = review_status(data, mods, cands)
        done = [c for c in cands.values() if status[c.name] in REVIEWED]
        weight = sum(c.statements for c in cands.values())
        print(f"\nPriority coverage: {len(done)} of {len(cands)} candidates reviewed, "
              f"{sum(c.statements for c in done) / max(weight, 1):.0%} of their uses in "
              f"statements (see {PRIORITY_FILE.relative_to(REPO)})")
        if THEOREMS_FILE.exists():
            print(statement_coverage(data, mods))
    return problems


# Triage: signals of junk values. The dump gives `bang`, `panic`, `default` and `guarded`
# (see `WellDefined.MirrorDump.signals`); `doc` is a match of `DOC_SIGNAL` in the docstring.

DOC_SIGNAL = re.compile(
    r"returns? (?:the )?`?default|default value|`default`|panic|out of bounds|out-of-bounds"
    r"|not found|invalid|junk|truncat|saturat|wraps? around|wrapping|clamp|unspecified"
    r"|returns? (?:`?0`?|zero|the length|`?\[\]`?|`?none`?)\b"
    r"|if .{0,40}\b(?:is|are) (?:zero|`?0`?|empty)", re.IGNORECASE)
SCORES = {"bang": 3, "panic": 3, "default": 2, "doc": 2, "guarded": -2, "junk lemma": 3,
          "statements": 2}


def decl_signals(d, scan=None, usage=None):
    """The signals of the declaration `d` (of a dump or the scan); with the scan and the usage
    counts, also `junk lemma` (it has one) and `statements` (formal-conjectures uses it)."""
    sigs = list(d.get("signals", []))
    if d["doc"] and DOC_SIGNAL.search(d["doc"]):
        sigs.append("doc")
    if scan and scan.get(d["name"], {}).get("njunk"):
        sigs.append("junk lemma")
    if usage and usage.get(d["name"], 0) >= MIN_STATEMENTS:
        sigs.append("statements")
    return sigs


def cmd_triage(prefix):
    data = load_dump()
    scan = {d["name"]: d for d in load_scan()} if SCAN_FILE.exists() else None
    usage = load_usage()[0] if USAGE_FILE.exists() else None
    mods, _ = existing_and_orphans()
    tagged = tagged_decls(data)
    rows = []
    for mod in mods:
        if prefix and not (mod == prefix or mod.startswith(prefix + ".")):
            continue
        marked = markers(mod)
        for d in data["decls"].get(mod, []):
            if d["kind"] == "instance" or d["name"] in tagged or d["name"] in marked:
                continue
            sigs = decl_signals(d, scan, usage)
            rows.append((sum(SCORES[s] for s in sigs), mod, d, sigs))
    rows.sort(key=lambda r: (-r[0], r[1], r[2]["line"]))
    for score, mod, d, sigs in rows:
        doc = (d["doc"] or "").strip().split("\n")[0][:90]
        print(f"{score:3} {d['name']}  [{', '.join(sigs)}]  ({mod}:{d['line']})")
        if doc:
            print(f"      {doc}")
    print(f"\n{len(rows)} unreviewed declarations")


# Priorities: which modules of Mathlib to tag (see the module docstring)

MIN_STATEMENTS = 3
MIN_USES_JUNK = 20
MIN_USES_SIGNAL = 100
PLAN_EXCLUDED = re.compile(r"Mathlib\.(Tactic|Util|Lean|Deprecated|Testing|Mathport)\b")
REVIEWED = ("tagged", "total", "skip")


def cmd_scan():
    r = run(["lake", "build", LIBRARY, TOOLS])
    if r.returncode != 0:
        print(r.stdout[-4000:] + r.stderr[-2000:])
        sys.exit(f"{LIBRARY} does not build")
    env = dict(os.environ, WD_SCAN_OUT=str(SCAN_FILE))
    r = run(["lake", "env", "lean", str(SCAN_SCRIPT.relative_to(REPO))], env)
    if r.returncode != 0:
        print(r.stdout[-4000:] + r.stderr[-2000:])
        sys.exit("the scan failed")
    print(f"wrote {SCAN_FILE.relative_to(REPO)}")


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


def load_scan():
    if not SCAN_FILE.exists():
        sys.exit(f"no scan at {SCAN_FILE}; run `scan` first")
    return json.loads(SCAN_FILE.read_text(encoding="utf-8"))["decls"]


def cmd_usage(root):
    """Run `USAGE_SCRIPT` in the formal-conjectures checkout `root`, importing its statements."""
    root = Path(root).resolve()
    src = root / USAGE_ROOT
    if not src.is_dir():
        sys.exit(f"{src} does not exist")
    # Only built modules can be imported; the checkout is not built from here.
    build = root / ".lake" / "build" / "lib" / "lean"
    paths = sorted(src.rglob("*.lean"))
    built = [p for p in paths if (build / p.relative_to(root)).with_suffix(".olean").exists()]
    if len(built) < len(paths):
        print(f"skipping {len(paths) - len(built)} modules that are not built in {root}")
    # Components are quoted one by one: some contain dots (`FormalConjectures.Arxiv.«0805.3777»`).
    mods = [".".join(c if IDENT_RE.match(c) else f"«{c}»"
                     for c in p.relative_to(root).with_suffix("").parts) for p in built]
    stdin = "".join(f"import {m}\n" for m in mods) + USAGE_SCRIPT.read_text(encoding="utf-8")
    USAGE_FILE.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, WD_USAGE_OUT=str(USAGE_FILE), WD_USAGE_ROOT=USAGE_ROOT,
               WD_USAGE_THEOREMS_OUT=str(THEOREMS_FILE))
    print(f"$ lake env lean --stdin  (in {root}, {len(mods)} imports)", flush=True)
    r = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, env=env, input=stdin,
                       capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout[-4000:] + r.stderr[-2000:])
        sys.exit("counting the statements failed")
    print(f"wrote {USAGE_FILE.relative_to(REPO)} and {THEOREMS_FILE.relative_to(REPO)}")


def load_usage():
    """The usage counts: of definitions, and of operations by carrier."""
    defs, ops = {}, {}
    for line in USAGE_FILE.read_text(encoding="utf-8").splitlines():
        if line.startswith("#"):
            continue
        count, kind, key, _ = line.split("\t")
        (defs if kind == "def" else ops)[key] = int(count)
    return defs, ops


class Candidate:
    """A definition of Mathlib worth reviewing (see the module docstring)."""

    def __init__(self, decl, statements, reasons):
        self.name = decl["name"]
        self.module = decl["module"]
        self.decl = decl
        self.statements = statements
        self.reasons = reasons

    def weight(self):
        """Uses in statements first; uses in Mathlib and junk lemmas break ties."""
        return (self.statements + 10 * min(self.decl["uses"], 2000) / 2000
                + (5 if self.decl["njunk"] else 0))


def candidates(scan, usage):
    out = {}
    for d in scan:
        if d["result"] != "data" or PLAN_EXCLUDED.match(d["module"]):
            continue
        n = usage.get(d["name"], 0)
        reasons = []
        if n >= MIN_STATEMENTS:
            reasons.append(f"{n} statements")
        if d["njunk"] and d["uses"] >= MIN_USES_JUNK:
            reasons.append(f"junk lemma `{d['junk'][0]}`")
        sigs = set(decl_signals(d)) & {"bang", "panic", "default", "doc"}
        if sigs and d["uses"] >= MIN_USES_SIGNAL:
            reasons.append("signal " + "/".join(sorted(sigs)))
        if reasons:
            out[d["name"]] = Candidate(d, n, reasons)
    return out


def statement_coverage(data, mods):
    """How many statements of formal-conjectures have all their definitions of Mathlib that return
    data reviewed, and how many have all their definitions of `FormalConjecturesForMathlib`
    reviewed as well (those of unmirrored or not vendored modules count as not reviewed)."""
    scan = {d["name"]: d for d in load_scan()}
    tagged = tagged_decls(data)
    marked = {}
    for mod in mods:
        marked.update(markers(mod))
    total = mathlib = full = 0
    for line in THEOREMS_FILE.read_text(encoding="utf-8").splitlines():
        _, _, names = line.partition("\t")
        total += 1
        names = names.split()
        todo = [n for n in names if n in scan and scan[n]["result"] == "data"
                and not PLAN_EXCLUDED.match(scan[n]["module"])
                and n not in tagged and n not in marked]
        if not todo:
            mathlib += 1
            if all(n in tagged or n in marked for n in names if n in vendored_names()):
                full += 1
    return (f"Statements of formal-conjectures whose definitions of Mathlib are all reviewed: "
            f"{mathlib} of {total} ({mathlib / max(total, 1):.0%}); "
            f"with those of {VENDORED} as well: {full} ({full / max(total, 1):.0%})")


def vendored_names():
    """The definitions of the vendored library used by the statements, from the usage counts."""
    if not hasattr(vendored_names, "cache"):
        vendored_names.cache = {
            line.split("\t")[2] for line in USAGE_FILE.read_text(encoding="utf-8").splitlines()
            if not line.startswith("#") and line.split("\t")[3].startswith(VENDORED)}
    return vendored_names.cache


def review_status(data, mods, cands):
    """For each candidate: `tagged`, `total`, `skip`, `open` (in a mirrored module) or
    `unmirrored`."""
    tagged = tagged_decls(data)
    mirrored = set(mods)
    marked = {}
    for mod in {c.module for c in cands.values()} & mirrored:
        marked.update(markers(mod))
    status = {}
    for c in cands.values():
        if c.name in tagged:
            status[c.name] = "tagged"
        elif c.name in marked:
            status[c.name] = marked[c.name]
        else:
            status[c.name] = "open" if c.module in mirrored else "unmirrored"
    return status


def ranked_modules(cands):
    by_mod = {}
    for c in cands.values():
        by_mod.setdefault(c.module, []).append(c)
    order = sorted(by_mod, key=lambda m: (-sum(c.weight() for c in by_mod[m]), m))
    return [(m, sorted(by_mod[m], key=lambda c: -c.weight())) for m in order]


def module_status(data, mod, mods, tagged):
    """`unmirrored`, `done`, or the number of open checklist entries of the mirror of `mod`."""
    if mod not in mods:
        return "unmirrored"
    if mod not in data["decls"]:
        return "not dumped"
    marked = markers(mod)
    todo = [d for d in data["decls"][mod] if d["kind"] != "instance"
            and d["name"] not in tagged and d["name"] not in marked]
    return f"{len(todo)} open" if todo else "done"


def cmd_plan(next_k):
    scan, (usage, ops) = load_scan(), load_usage()
    cands = candidates(scan, usage)
    ranked = ranked_modules(cands)
    mods, _ = existing_and_orphans()
    if next_k is not None:
        print(" ".join([m for m, _ in ranked if m not in mods][:next_k]))
        return
    data = load_dump()
    tagged = tagged_decls(data)
    status = review_status(data, mods, cands)
    total = sum(c.statements for c in cands.values())
    header = USAGE_FILE.read_text(encoding="utf-8").splitlines()[0].lstrip("# ")
    lines = [
        "# Priorities for tagging Mathlib",
        "",
        "Generated by `python3 scripts/mirror.py plan`; do not edit. The rules are in the",
        "docstring of `scripts/mirror.py`: a *candidate* is a definition returning data that",
        "the statements of formal-conjectures use, or that has a junk lemma or a triage signal and",
        f"is used often in Mathlib. Statements: {header}.",
        "",
        f"{len(cands)} candidates in {len(ranked)} modules; "
        f"{sum(1 for c in cands.values() if status[c.name] in REVIEWED)} reviewed.",
        "",
        "| rank | module | status | cumulative uses | candidates (✓ reviewed) |",
        "|---:|---|---|---:|---|",
    ]
    acc = 0
    for i, (mod, cs) in enumerate(ranked, 1):
        acc += sum(c.statements for c in cs)
        names = ", ".join(f"`{c.name}`{' ✓' if status[c.name] in REVIEWED else ''} "
                          f"({'; '.join(c.reasons)})" for c in cs)
        lines.append(f"| {i} | `{mod}` | {module_status(data, mod, mods, tagged)} | "
                     f"{acc / max(total, 1):.0%} | {names} |")
    lines += [
        "",
        "## Operations by carrier",
        "",
        "Junk values of notation (`a - b` in `ℝ≥0∞`) are tagged where the instance's class is",
        "declared, so they do not show up above. Number of statements using each:",
        "",
        "| statements | operation |",
        "|---:|---|",
    ]
    lines += [f"| {n} | `{op}` |" for op, n in sorted(ops.items(), key=lambda kv: -kv[1])
              if n >= MIN_STATEMENTS]
    write_if_changed(PRIORITY_FILE, "\n".join(lines) + "\n")
    print(f"wrote {PRIORITY_FILE.relative_to(REPO)}: {len(cands)} candidates in {len(ranked)} "
          f"modules")


def cmd_bump():
    changes, orphans = cmd_sync()
    print("\nChanges of the checklists:")
    for mod, (added, removed) in changes.items():
        if added or removed:
            print(f"  {mod}: {len(added)} new, {len(removed)} removed")
            for n in removed:
                print(f"    removed: {n}")
    return cmd_check(False)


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
        return 1 if cmd_check("-v" in args) else 0
    elif cmd == "triage":
        cmd_triage(args[0] if args else None)
    elif cmd == "bump":
        return 1 if cmd_bump() else 0
    elif cmd == "untagged":
        flags = ("--core", "--last", "-v")
        cmd_untagged([unquote(a) for a in args if a not in flags], "--core" in args,
                     "--last" in args, "-v" in args)
    elif cmd == "scan":
        cmd_scan()
    elif cmd == "usage" and len(args) == 1:
        cmd_usage(args[0])
    elif cmd == "plan":
        n = args[args.index("--next") + 1:][:1] if "--next" in args else []
        if "--next" in args and not (n and n[0].isdigit()):
            sys.exit("usage: mirror.py plan [--next N]")
        cmd_plan(int(n[0]) if n else None)
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
