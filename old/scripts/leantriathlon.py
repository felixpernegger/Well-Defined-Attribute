#!/usr/bin/env python3
"""Generate and run the LeanTriathlon benchmark files `old/benchmark/LeanTriathlon/<Name>.lean`.

  gen CHECKOUT [--force]   write one file per problem from `CHECKOUT/LiveLeanTriathlonSorry/*/All.lean`
                           (a checkout of project-numina/LeanTriathlon at the commit pinned in
                           `old/benchmark/README.md`). The files are then maintained by hand, so
                           existing ones are only overwritten with `--force`.
  run [NAME…]              run the files (all, or the given problems) one at a time with
                           `lake env lean` and write `status.tsv` (and the logs to `.lake/`).

Each file keeps the upstream text up to these mechanical changes: no `module` system (`public
import` becomes `import`, `@[expose] public section` is dropped), `import WellDefinedBenchmark`
(the tags and the discharger), imports of other problems replaced by their imports,
`@[well_defined for body]` on every `def` and `abbrev`, and `#well_defined_obligations` plus
`prove_well_defined` after each main statement: the declarations of `section Main` tagged `AMS`
or `stacks`, otherwise its theorems.
"""

import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
OUT = REPO / "old" / "benchmark" / "LeanTriathlon"
LOGS = REPO / ".lake" / "leantriathlon"
STATUS = OUT / "status.tsv"
UPSTREAM = "LiveLeanTriathlonSorry"
TIMEOUT = 1200
LEAN_OPTS = ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]

IMPORT_RE = re.compile(r"^(?:public )?(?:meta )?import (\S+)\s*$")
PROBLEM_IMPORT_RE = re.compile(rf"^{UPSTREAM}\.(\w+)\.All$")
ATTR_LINE_RE = re.compile(r"^@\[([^\]]*)\]\s*$")
DECL_RE = re.compile(
    r"^(?P<attr>@\[(?P<attrs>[^\]]*)\]\s*)?(?P<mods>(?:private |protected )?(?:noncomputable )?)"
    r"(?P<kind>theorem|lemma|instance|def|abbrev)\s+(?P<name>[^\s:({\[]+)")
MAIN_ATTR_RE = re.compile(r"\b(AMS|stacks)\b")


def problem_imports(src, name, seen=None):
    """The imports of problem `name`, with imports of other problems replaced by theirs."""
    seen = seen if seen is not None else set()
    seen.add(name)
    out = []
    for line in (src / name / "All.lean").read_text(encoding="utf-8").splitlines():
        m = IMPORT_RE.match(line)
        if not m:
            continue
        p = PROBLEM_IMPORT_RE.match(m.group(1))
        if p:
            if p.group(1) not in seen:
                out += problem_imports(src, p.group(1), seen)
        elif m.group(1) not in out:
            out.append(m.group(1))
    return out


def main_statements(lines):
    """Indices of the lines starting a main statement, with the declared names."""
    start = next((i for i, l in enumerate(lines) if l.strip() == "section Main"), 0)
    decls = []
    for i in range(start, len(lines)):
        m = DECL_RE.match(lines[i])
        if not m:
            continue
        attrs = m.group("attrs") or ""
        if i > 0 and (a := ATTR_LINE_RE.match(lines[i - 1])):
            attrs += "," + a.group(1)
        decls.append((i, m.group("kind"), m.group("name"), bool(MAIN_ATTR_RE.search(attrs))))
    marked = [(i, n) for i, _, n, mk in decls if mk]
    return marked or [(i, n) for i, k, n, _ in decls if k in ("theorem", "lemma")]


def decl_end(lines, i):
    """The index of the next top-level command after the declaration starting at line `i`."""
    j = i + 1
    while j < len(lines) and not (lines[j][:1].strip() and not lines[j].startswith("|")):
        j += 1
    while j > i + 1 and not lines[j - 1].strip():
        j -= 1
    return j


def tag_defs(lines):
    """Add `well_defined for body` to every `def` and `abbrev`."""
    out = []
    for line in lines:
        m = DECL_RE.match(line)
        if m and m.group("kind") in ("def", "abbrev"):
            if m.group("attr"):
                line = line.replace("@[", "@[well_defined for body, ", 1)
            elif out and ATTR_LINE_RE.match(out[-1]):
                out[-1] = out[-1].replace("@[", "@[well_defined for body, ", 1)
            elif out and out[-1].strip() == "noncomputable":
                out.insert(len(out) - 1, "@[well_defined for body]")
            else:
                out.append("@[well_defined for body]")
        out.append(line)
    return out


def render(src, name):
    text = (src / name / "All.lean").read_text(encoding="utf-8")
    lines = text.splitlines()
    # The copyright header, kept verbatim.
    head_end = next(i for i, l in enumerate(lines) if l.strip() == "module")
    header = lines[:head_end]
    body_start = next(i for i, l in enumerate(lines) if "public section" in l) + 1
    body = lines[body_start:]
    while body and not body[0].strip():
        body.pop(0)
    imports = list(dict.fromkeys(problem_imports(src, name)))
    dropped = [m.group(1) for l in lines[head_end:body_start] if (m := IMPORT_RE.match(l))
               and PROBLEM_IMPORT_RE.match(m.group(1))]
    out = header + [f"import {i}" for i in imports] + ["import WellDefinedBenchmark", ""]
    out += [
        f"/-! # LeanTriathlon: `{name}`",
        "",
        f"Mirrored from `{UPSTREAM}/{name}/All.lean` by `old/scripts/leantriathlon.py`, then",
        "maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source",
        "and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.",
        "-/",
        "",
    ]
    if dropped:
        out += [f"-- ported: the upstream file imports `{d}`; its imports are inlined above."
                for d in dropped] + [""]
    mains = main_statements(body)
    for i, n in reversed(mains):
        j = decl_end(body, i)
        body[j:j] = ["", f"#well_defined_obligations {n}", f"prove_well_defined {n}"]
    out += tag_defs(body)
    return "\n".join(out).rstrip("\n") + "\n", [n for _, n in mains]


def gen(args):
    src = Path(args[0]) / UPSTREAM
    force = "--force" in args
    OUT.mkdir(parents=True, exist_ok=True)
    names = sorted(p.parent.name for p in src.glob("*/All.lean"))
    for n in names:
        path = OUT / f"{n}.lean"
        if path.exists() and not force:
            print(f"{path.name} exists (hand-maintained), skipped; pass --force to overwrite")
            continue
        text, mains = render(src, n)
        path.write_text(text, encoding="utf-8")
        print(path.name, ", ".join(mains))


def run(args):
    names = args or sorted(p.stem for p in OUT.glob("*.lean"))
    LOGS.mkdir(parents=True, exist_ok=True)
    status = {}
    if STATUS.exists():
        for line in STATUS.read_text(encoding="utf-8").splitlines()[1:]:
            status[line.split("\t")[0]] = line
    for n in names:
        try:
            r = subprocess.run(["lake", "env", "lean", *LEAN_OPTS, str(OUT / f"{n}.lean")],
                               cwd=REPO, capture_output=True, text=True, timeout=TIMEOUT)
            log = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            log = "timeout"
        (LOGS / f"{n}.log").write_text(log, encoding="utf-8")
        errors = re.findall(r"^\S+:\d+:\d+: error(?:\([^)]*\))?: (.*)$", log, re.M)
        wd = [e for e in errors if e.startswith("could not prove that")]
        sorries = len(re.findall(r"^\s*-- sorry:", (OUT / f"{n}.lean").read_text(), re.M))
        if log == "timeout":
            st = "timeout"
        elif len(errors) > len(wd):
            st = "error"
        elif wd:
            st = "fail"
        else:
            st = "sorry" if sorries else "pass"
        other = next((e for e in errors if e not in wd), "")
        status[n] = f"{n}\t{st}\t{len(wd)}\t{sorries}\t{other[:120]}"
        print(status[n], flush=True)
    STATUS.write_text("problem\tstatus\twd_failures\tsorries\tfirst_other_error\n"
                      + "\n".join(status[k] for k in sorted(status)) + "\n", encoding="utf-8")


def main():
    cmd, args = sys.argv[1], sys.argv[2:]
    {"gen": gen, "run": run}[cmd](args)


if __name__ == "__main__":
    main()
