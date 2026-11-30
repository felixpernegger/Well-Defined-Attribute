#!/usr/bin/env python3
"""Run the benchmark files of `benchmark/` (see `benchmark/README.md`), and generate the
files of `Archive/benchmark/` (see `Archive/benchmark/README.md`) and their port to the new design.

`run`, `buckets` and `triaged` act on `benchmark/` (logs in `.lake/new-<suite>/`), or with
`--old` on `Archive/benchmark/` (logs in `.lake/<suite>/`). `gen`, `refute`, `dump` and `port` are
tools of the old design and always act on `Archive/benchmark/`.

  gen SUITE SRC [--force]   write one file per problem from the upstream tree `SRC` (a checkout at
                            the commit pinned in `Archive/benchmark/README.md`). The files are then
                            maintained by hand, so existing ones are only overwritten with
                            `--force`.
  run SUITE [-j N] [NAME…]  run the files (all, or the given problems) with `lake env lean`, `N`
                            at a time (default 1; each process needs ~1 GB of its own besides the
                            shared Mathlib files, so `-j 3` fits in 16 GB), and update `status.tsv`
                            (logs in `.lake/<suite>/`).
  refute SUITE [NAME…]      for the failing problems (or the given ones), run a copy in which
                            every `prove_well_defined X` without a proof tests each unsolved
                            obligation with `plausible` (logs in `.lake/<suite>-refute/`).
  buckets SUITE             one row per unsolved obligation (from both kinds of logs) in
                            `triage.tsv`: theorem, kind of side condition, whether hypotheses are
                            in context, and the `plausible` verdict (`refuted` means that the junk
                            value is reachable under the hypotheses).

Suites: `leantriathlon` (`LiveLeanTriathlonSorry/<Name>/All.lean` → `LeanTriathlon/<Name>.lean`),
and the collections of formal-conjectures, in `FormalConjectures/`: `erdos`
(`FormalConjectures/ErdosProblems/<N>.lean` → `FormalConjectures/ErdosProblems/<N>.lean`),
`wikipedia` (`FormalConjectures/Wikipedia/<Name>.lean` → `FormalConjectures/Wikipedia/<Name>.lean`),
`green` (`FormalConjectures/GreensOpenProblems/<N>.lean` → the same path), and likewise `arxiv`,
`books`, `hilbert`, `kourovka`, `litt`, `mathoverflow`, `millennium`, `quantum`, `optimization`,
`other`, `paper`, `wotw` (`WrittenOnTheWallII`) and `oeis`. Problems in subfolders (`Arxiv/<id>/<Name>.lean`)
keep their relative path, which is also their name for `run`.

Each file keeps the upstream text up to these mechanical changes: no `module` system (`public
import` becomes `import`, `@[expose] public section` is dropped), `import WellDefinedOldBenchmark`
(the tags and the discharger), imports of other problems inlined (`erdos`: their bodies;
`leantriathlon`: their imports), `@[well_defined for body]` on every `def` and `abbrev`, and
`#well_defined_obligations` plus `prove_well_defined` after each main statement.
"""

import fcntl
import json
import os
import re
import signal
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
BENCH = REPO / "Archive" / "benchmark"
NEW_BENCH = REPO / "benchmark"
TIMEOUT = 1200
LEAN_OPTS = ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]



def run_lean(opts, path):
    """Run `lake env lean opts path`; its output and return code (`"timeout"`, `None` when it
    exceeds `TIMEOUT`). The process runs in a session of its own, so that a timeout also kills the
    `lean` process started by `lake` (which would otherwise stay alive with its memory)."""
    proc = subprocess.Popen(["lake", "env", "lean", *opts, str(path)], cwd=REPO, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=TIMEOUT)
        return out, proc.returncode
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        return "timeout", None


IMPORT_RE = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(\S+)\s*$")
ATTR_LINE_RE = re.compile(r"^@\[([^\]]*)\]\s*$")
DECL_RE = re.compile(
    r"^(?P<attr>@\[(?P<attrs>[^\]]*)\]\s*)?(?P<mods>(?:private |protected )?(?:noncomputable )?)"
    r"(?P<kind>theorem|lemma|instance|def|abbrev)\s+(?P<name>[^\s:({\[]+)")


def in_comment(lines):
    """For each line, whether it starts inside a block comment or docstring."""
    out, depth = [], 0
    for line in lines:
        out.append(depth > 0)
        depth = max(0, depth + line.count("/-") - line.count("-/"))
    return out


def attr_block(lines, i):
    """The first line of the attribute block `@[…]` (possibly over several lines) right before
    line `i`, if there is one."""
    if i == 0 or not lines[i - 1].split(" --")[0].rstrip().endswith("]"):
        return None
    for j in range(i - 1, max(-1, i - 8), -1):
        if not lines[j].strip() or lines[j].rstrip().endswith("-/"):
            return None
        block = "\n".join(lines[j:i])
        if lines[j].startswith("@[") and block.count("[") == block.count("]"):
            return j
    return None


def decls(lines):
    """The declarations starting at column 0 (outside comments): (index, kind, name, attributes)."""
    out = []
    for i, (line, c) in enumerate(zip(lines, in_comment(lines))):
        m = None if c else DECL_RE.match(line)
        if not m:
            continue
        attrs = m.group("attrs") or ""
        if (j := attr_block(lines, i)) is not None:
            attrs += "," + " ".join(lines[j:i])
        out.append((i, m.group("kind"), m.group("name"), attrs))
    return out


def decl_end(lines, i):
    """The index of the next top-level command after the declaration starting at line `i`."""
    j = i + 1
    while j < len(lines) and not (lines[j][:1].strip() and not lines[j].startswith("|")
                                  or re.match(r"\s+end\b", lines[j])):  # an indented `end Ns`
        j += 1
    while j > i + 1 and not lines[j - 1].strip():
        j -= 1
    return j


def tag_defs(lines):
    """Add `well_defined for body` to every `def` and `abbrev` (outside comments)."""
    out = []
    for i, (line, c) in enumerate(zip(lines, in_comment(lines))):
        m = None if c else DECL_RE.match(line)
        if m and m.group("kind") in ("def", "abbrev"):
            j = attr_block(lines, i)
            if m.group("attr"):
                line = line.replace("@[", "@[well_defined for body, ", 1)
            elif j is not None:
                k = len(out) - (i - j)
                out[k] = out[k].replace("@[", "@[well_defined for body, ", 1)
            elif out and out[-1].strip() == "noncomputable":
                out.insert(len(out) - 1, "@[well_defined for body]")
            else:
                out.append("@[well_defined for body]")
        out.append(line)
    return out


def add_checks(body, mains):
    """Insert `#well_defined_obligations` and `prove_well_defined` after each main statement."""
    for i, n in reversed(mains):
        j = decl_end(body, i)
        body[j:j] = ["", f"#well_defined_obligations {n}", f"prove_well_defined {n}"]
    return body


def split_file(lines):
    """The copyright header, the import lines, the lines between them and the body, and the body
    (after `@[expose] public section`)."""
    # Files outside the module system start with their imports.
    head_end = next((i for i, l in enumerate(lines) if l.strip() == "module"),
                    next(i for i, l in enumerate(lines) if IMPORT_RE.match(l)) - 1)
    body_start = next((i for i, l in enumerate(lines) if "public section" in l), None)
    if body_start is None:  # no `public section`: the body starts after the imports
        body_start = max(i for i, l in enumerate(lines) if IMPORT_RE.match(l))
    body_start += 1
    imports = [m.group(1) for l in lines[head_end:body_start] if (m := IMPORT_RE.match(l))]
    middle = [l for l in lines[head_end + 1:body_start - 1] if not IMPORT_RE.match(l)]
    body = lines[body_start:]
    while body and not body[0].strip():
        body.pop(0)
    return lines[:head_end], imports, middle, body


class LeanTriathlon:
    """LeanTriathlon: `LiveLeanTriathlonSorry/<Name>/All.lean`. Main statements are the
    declarations of `section Main` tagged `AMS` or `stacks`, otherwise its theorems."""
    name = "leantriathlon"
    out = BENCH / "LeanTriathlon"
    upstream = "LiveLeanTriathlonSorry"
    problem_import_re = re.compile(r"^LiveLeanTriathlonSorry\.(\w+)\.All$")
    main_attr_re = re.compile(r"\b(AMS|stacks)\b")

    def names(self, src):
        return sorted(p.parent.name for p in (src / self.upstream).glob("*/All.lean"))

    def lines(self, src, name):
        return (src / self.upstream / name / "All.lean").read_text(encoding="utf-8").splitlines()

    def problem_imports(self, src, name, seen=None):
        """The imports of problem `name`, with imports of other problems replaced by theirs."""
        seen = seen if seen is not None else set()
        seen.add(name)
        out = []
        for line in self.lines(src, name):
            m = IMPORT_RE.match(line)
            if not m:
                continue
            p = self.problem_import_re.match(m.group(1))
            if p:
                if p.group(1) not in seen:
                    out += self.problem_imports(src, p.group(1), seen)
            elif m.group(1) not in out:
                out.append(m.group(1))
        return out

    def main_statements(self, lines):
        start = next((i for i, l in enumerate(lines) if l.strip() == "section Main"), 0)
        ds = [d for d in decls(lines) if d[0] >= start]
        marked = [(i, n) for i, _, n, a in ds if self.main_attr_re.search(a)]
        return marked or [(i, n) for i, k, n, _ in ds if k in ("theorem", "lemma")]

    def render(self, src, name):
        header, own_imports, _, body = split_file(self.lines(src, name))
        imports = list(dict.fromkeys(self.problem_imports(src, name)))
        dropped = [i for i in own_imports if self.problem_import_re.match(i)]
        out = header + [f"import {i}" for i in imports] + ["import WellDefinedOldBenchmark", ""]
        out += [
            f"/-! # LeanTriathlon: `{name}`",
            "",
            f"Mirrored from `{self.upstream}/{name}/All.lean` by `scripts/benchmark.py`,",
            "then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the",
            "source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.",
            "-/",
            "",
        ]
        if dropped:
            out += [f"-- ported: the upstream file imports `{d}`; its imports are inlined above."
                    for d in dropped] + [""]
        mains = self.main_statements(body)
        out += tag_defs(add_checks(body, mains))
        return "\n".join(out).rstrip("\n") + "\n", [n for _, n in mains]


PRUNE_OFF = ["-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.",
             "set_option well_defined.pruneContext false"]
LINTER_OPTION_RE = re.compile(r"^set_option linter\.style\.(category_answer|category|ams_linter|"
                              r"answer|formal_proof|exists_implication|latex_docstring|"
                              r"namespace|stub|answer_attribute)\b.*$")


class Collection:
    """A collection of formal-conjectures: `FormalConjectures/<dir>/<Name>.lean`. Main statements
    are the declarations tagged `category research …`, `textbook`, `undergraduate`, `graduate` or
    `high_school` (not `test` or `API`). An imported problem (`FormalConjectures.…`) is inlined:
    its body comes first, without checks of its own statements."""
    main_attr_re = re.compile(
        r"\bcategory\s+(research|textbook|undergraduate|graduate|high_school)\b")

    def __init__(self, name, dir):
        self.name, self.out = name, BENCH / "FormalConjectures" / dir
        self.collection = f"FormalConjectures/{dir}"

    def names(self, src):
        """The problems, as paths relative to the collection without `.lean` (`Foo`, or
        `0911.2077/Conjecture6_3` in a subfolder)."""
        root = src / self.collection
        names = ("/".join(c.strip("«»") for c in p.relative_to(root).with_suffix("").parts)
                 for p in root.rglob("*.lean"))
        return sorted(names, key=lambda n: (len(n), n) if n.isdigit() else (0, n))

    def path(self, src, module):
        """The source file of a module `FormalConjectures.…`. Components may be written `«28»`
        or `«0912.2382»`, so dots inside `«…»` do not separate components."""
        parts = re.findall(r"«([^»]*)»|([^.]+)", module)
        return src / ("/".join(a or b for a, b in parts) + ".lean")

    def lines_of(self, path):
        return path.read_text(encoding="utf-8").splitlines()

    def inline(self, src, imports, seen):
        """The imports of non-problems, and the inlined bodies of problems, of `imports`."""
        plain, bodies = [], []
        for i in imports:
            if not i.startswith("FormalConjectures."):
                plain.append(i)
                continue
            if i in seen:
                continue
            seen.add(i)
            _, sub, _, body = split_file(self.lines_of(self.path(src, i)))
            p, b = self.inline(src, sub, seen)
            plain += p
            rel = self.path(src, i).relative_to(src)
            bodies += b + [f"-- ported: inlined from `{rel}`, which the upstream file imports.", ""]
            bodies += body + [""]
        return plain, bodies

    def render(self, src, name):
        path = src / self.collection / f"{name}.lean"
        if not path.exists():
            path = path.with_name(f"«{path.stem}».lean")
        header, imports, middle, body = split_file(self.lines_of(path))
        plain, inlined = self.inline(src, imports, set())
        mains = [(i, n) for i, _, n, a in decls(body) if self.main_attr_re.search(a)]
        out = header + [f"import {i}" for i in dict.fromkeys(plain)] + ["import WellDefinedOldBenchmark"]
        out += ["", *PRUNE_OFF]
        out += middle
        out += [
            f"/-! Mirrored from `{path.relative_to(src)}` (formal-conjectures) by",
            "`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`).",
            "See `Archive/benchmark/README.md` for the source and the markers, and",
            f"`Archive/benchmark/{self.collection}/RESULTS.md` for the triage. -/",
            "",
        ]
        out += tag_defs(inlined + add_checks(body, mains))
        # The linters of `FormalConjecturesUtil` are not vendored, so their options do not exist.
        out = [f"-- ported: (linter not vendored) {l}" if LINTER_OPTION_RE.match(l) else l
               for l in out]
        return "\n".join(out).rstrip("\n") + "\n", [n for _, n in mains]


class MiniF2F:
    """miniF2F (`MiniF2F/{V1,V2s}/{Valid,Test}.lean`, generated by `Archive/scripts/minif2f.py`).
    Run with `autoImplicit` on, as in the original benchmark environment."""
    name = "minif2f"
    out = BENCH / "MiniF2F"
    opts = ["-Dpp.unicode.fun=true"]


class NewDesign:
    """The port of a suite to the new design: `benchmark/<same path>`, logs in
    `.lake/new-<suite>/`."""

    def __init__(self, suite):
        self.base, self.name = suite, "new-" + suite.name
        self.out = NEW_BENCH / suite.out.relative_to(BENCH)
        self.opts = getattr(suite, "opts", LEAN_OPTS)


SUITES = {s.name: s for s in (LeanTriathlon(), MiniF2F(), Collection("erdos", "ErdosProblems"),
                               Collection("wikipedia", "Wikipedia"),
                               Collection("green", "GreensOpenProblems"),
                               *(Collection(n, d) for n, d in [
                                   ("arxiv", "Arxiv"), ("books", "Books"),
                                   ("hilbert", "HilbertProblems"), ("kourovka", "Kourovka"),
                                   ("litt", "LittProblems"), ("mathoverflow", "Mathoverflow"),
                                   ("millennium", "Millennium"), ("quantum", "OpenQuantumProblems"),
                                   ("optimization", "OptimizationConstants"), ("other", "Other"),
                                   ("paper", "Paper"), ("wotw", "WrittenOnTheWallII"),
                                   ("oeis", "OEIS")]))}


def gen(suite, args):
    src, force = Path(args[0]), "--force" in args
    out = Path(args[args.index("--out") + 1]) if "--out" in args else suite.out
    out.mkdir(parents=True, exist_ok=True)
    for n in suite.names(src):
        path = out / f"{n}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists() and not force:
            print(f"{n}.lean exists (hand-maintained), skipped; pass --force to overwrite")
            continue
        text, mains = suite.render(src, n)
        path.write_text(text, encoding="utf-8")
        print(f"{n}.lean", ", ".join(mains))


def check(suite, n):
    """Run one benchmark file; its `status.tsv` line."""
    out, logs = suite.out, REPO / ".lake" / suite.name
    log, code = run_lean(getattr(suite, "opts", LEAN_OPTS), out / f"{n}.lean")
    (logs / f"{n}.log").parent.mkdir(parents=True, exist_ok=True)
    (logs / f"{n}.log").write_text(log, encoding="utf-8")
    errors = re.findall(r"^\S+:\d+:\d+: error(?:\([^)]*\))?: (.*)$", log, re.M)
    wd = [e for e in errors if e.startswith("could not prove that")]
    sorries = len(re.findall(r"^[\s·]*-- sorry:", (out / f"{n}.lean").read_text(), re.M))
    if code is None:
        st = "timeout"
    elif len(errors) > len(wd):
        st = "error"
    elif wd:
        st = "fail"
    elif code != 0:
        # No error message, but Lean did not finish (killed for memory, a crash, a `lake` error):
        # not a pass.
        st = "crash"
    else:
        st = "sorry" if sorries else "pass"
    other = next((e for e in errors if e not in wd), "")
    if st == "crash":
        other = f"exit code {code}: " + (log.strip().splitlines() or [""])[-1]
    return f"{n}\t{st}\t{len(wd)}\t{sorries}\t{other[:120]}"


def run(suite, args):
    jobs = 1
    if "-j" in args:
        i = args.index("-j")
        jobs, args = int(args[i + 1]), args[:i] + args[i + 2:]
    status_file = suite.out / "status.tsv"
    names = args or sorted(str(p.relative_to(suite.out).with_suffix(""))
                           for p in suite.out.rglob("*.lean"))
    logs = REPO / ".lake" / suite.name
    logs.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(jobs) as pool:
        for n, line in zip(names, pool.map(lambda n: check(suite, n), names)):
            print(line, flush=True)
            # Written after every problem, so that an interrupted run keeps its results. The file
            # is read again under a lock each time: several runs of the same suite (e.g. by
            # parallel agents) each only replace the lines of their own problems.
            with open(logs / "status.lock", "w") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                status = {}
                if status_file.exists():
                    for old in status_file.read_text(encoding="utf-8").splitlines()[1:]:
                        status[old.split("\t")[0]] = old
                status[n] = line
                status_file.write_text(
                    "problem\tstatus\twd_failures\tsorries\tfirst_other_error\n"
                    + "\n".join(status[k] for k in sorted(status)) + "\n", encoding="utf-8")


# `wd_refute`: test the goal with `plausible`, report the verdict and close the goal.
REFUTE_TACTIC = """
open Lean Elab Tactic in
/-- Test the main goal with `plausible`, log the verdict as `WD_REFUTE <verdict>`, close it. -/
elab "wd_refute" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let s ← saveState
  try
    evalTactic (← `(tactic| plausible (config := { numInst := 200 })))
    logInfo m!"WD_REFUTE untested-ok: {ty}"
  catch e =>
    let msg ← e.toMessageData.toString
    s.restore
    let verdict := if (msg.splitOn "counter-example").length > 1 then "refuted"
      else if (msg.splitOn "testable").length > 1 then "untestable" else "error"
    logInfo m!"WD_REFUTE {verdict}: {ty}\n{msg}"
    admitGoal g
"""

# A failing check: of a declaration `'foo'`, or of a pattern (`declare_well_defined`), whose text
# stands in for the name.
FAIL_RE = re.compile(r"^\S+:(\d+):\d+: error(?:\([^)]*\))?: could not prove that "
                     r"(?:'|the pattern\n\s*)(.+?)(?:' |\n)is well "
                     r"defined(?: assuming its conditions)?, unsolved obligations:\n(.*?)"
                     r"(?:^\(prove them with .*?\n)?(?=^\S+:\d+:\d+: |\Z)", re.M | re.S)
REFUTE_RE = re.compile(r"^\S+:(\d+):\d+: info: WD_REFUTE (\S+): (.*?)(?=^\S+:\d+:\d+: |\Z)",
                       re.M | re.S)
KINDS = [("def", r"\.WellDefinedAt"), ("tsum", r"Summable"),
         ("limsup", r"IsBoundedUnder|IsCoboundedUnder"), ("bdd", r"BddAbove|BddBelow"),
         ("nonempty", r"Nonempty"), ("finite", r"\bFinite\b|\.Finite\b"),
         ("integral", r"Integrable|AEStronglyMeasurable"), ("deriv", r"Differentiable"),
         ("order", r"IsOfFin"), ("ne_zero", r"≠ 0\b"), ("pos", r"\b0 [<≤]|[<≤] 0\b"),
         ("le", r"≤|<")]
REL_RE = re.compile(r"[=≤<≥>∈∉≠∣∧∨¬→]|\b[A-Z]\w*\b.*\b\w")


def kind_of(goal):
    tgt = goal.split("⊢", 1)[-1]
    return next((k for k, r in KINDS if re.search(r, tgt)), "other")


def guarded(goal):
    """Whether the context of a goal has a hypothesis (a line whose type looks like a `Prop`)."""
    ctx = goal.split("⊢", 1)[0].splitlines()
    return any(" : " in l and REL_RE.search(l.split(" : ", 1)[1]) for l in ctx)


ASYMPTOTIC_RE = re.compile(r"atTop|Tendsto|=O\[|=o\[|~\[|=Θ\[|≪|≫|limsup|liminf|∀ᶠ|∃ᶠ|density|Density")
PROOF_RE = re.compile(r":=\s*(?:by|sorry)\b")


def statement(text):
    """The text of a declaration up to its proof: the first `:= by` / `:= sorry` outside
    brackets. A plain first `:=` would stop at a named argument `(T := 1)` or a `let`."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth -= 1
        elif depth == 0 and PROOF_RE.match(text, i):
            return text[:i]
    return text


def asymptotic(path):
    """For each theorem of a benchmark file (by its name as written), whether its statement is
    asymptotic: junk at finitely many values cannot matter there. A statement `type_of% X` is
    asymptotic if the theorem `X` of the same file is."""
    lines = path.read_text(encoding="utf-8").splitlines()
    out, refs = {}, {}
    for i, k, n, _ in decls(lines):
        if k in ("theorem", "lemma"):
            text = statement("\n".join(lines[i:decl_end(lines, i)]))
            out[n] = bool(ASYMPTOTIC_RE.search(text))
            refs[n] = re.findall(r"type_of%\s*@?([^\s()]+)", text)
    for n in out:  # theorems only refer to earlier ones, so one pass in order suffices
        out[n] = out[n] or any(out.get(r, False) for r in refs[n])
    return out


def refute(suite, args):
    out, logs = suite.out, REPO / ".lake" / f"{suite.name}-refute"
    logs.mkdir(parents=True, exist_ok=True)
    status = suite.out / "status.tsv"
    names = args or [l.split("\t")[0] for l in status.read_text().splitlines()[1:]
                     if l.split("\t")[1] == "fail"]
    for n in names:
        lines = (out / f"{n}.lean").read_text(encoding="utf-8").splitlines()
        last_import = max(i for i, l in enumerate(lines) if IMPORT_RE.match(l))
        body = [re.sub(r"^prove_well_defined (\S+)$", r"prove_well_defined \1 by all_goals ((try wd_unfold); wd_refute)", l)
                for l in lines[last_import + 1:]]
        text = "\n".join(lines[:last_import + 1]) + "\n" + REFUTE_TACTIC + "\n".join(body) + "\n"
        copy = logs / f"{n}.lean"
        copy.parent.mkdir(parents=True, exist_ok=True)
        copy.write_text(text, encoding="utf-8")
        log, _ = run_lean(LEAN_OPTS, copy)
        (logs / f"{n}.log").write_text(log, encoding="utf-8")
        verdicts = re.findall(r"WD_REFUTE (\S+):", log)
        print(n, " ".join(f"{v}={verdicts.count(v)}" for v in sorted(set(verdicts))), flush=True)


def buckets(suite, args):
    """Write `triage.tsv`: one row per unsolved obligation of the failing problems."""
    logs, rlogs = REPO / ".lake" / suite.name, REPO / ".lake" / f"{suite.name}-refute"
    status = suite.out / "status.tsv"
    rows = ["problem\ttheorem\tkind\tguarded\tasymptotic\tverdict\tgoal"]
    for l in status.read_text().splitlines()[1:]:
        n, st = l.split("\t")[:2]
        if st != "fail":
            continue
        rlog = rlogs / f"{n}.log"
        verdicts = []
        if rlog.exists():
            # Obligations are reported in the same order as in the failing run.
            verdicts = [(v, g.strip()) for _, v, g in REFUTE_RE.findall(rlog.read_text())]
        asym = asymptotic(suite.out / f"{n}.lean")
        goals = [(thm, goal) for _, thm, block in FAIL_RE.findall((logs / f"{n}.log").read_text())
                 for goal in re.split(r"\n\s*\n", block.strip())]
        if len(verdicts) != len(goals):
            verdicts = [("?", "")] * len(goals)
        for (thm, goal), (v, _) in zip(goals, verdicts):
            tgt = " ".join(goal.split("⊢", 1)[-1].split())
            a = asym.get(thm, next((v for k, v in asym.items() if k.endswith("." + thm)
                                    or thm.endswith("." + k)), False))
            rows.append("\t".join([n, thm, kind_of(goal), str(guarded(goal)).lower(),
                                   str(a).lower(), v, tgt[:200]]))
    (suite.out / "triage.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(len(rows) - 1, "unsolved obligations")


# Porting a benchmark file of the old design to the new one (`port`).
PORT_IMPORTS = {"WellDefinedOldBenchmark": "WellDefinedBenchmark", "WellDefinedOld": "WellDefined",
                "WellDefinedOldMathlib": "WellDefinedMathlib"}
ATTR_RE = re.compile(r"^@\[(?P<inner>.*)\]\s*$")
PROVE_RE = re.compile(r"^prove_well_defined (?P<name>\S+)(?: by(?P<rest>.*))?$")
WD_UNFOLD_RE = re.compile(r"\(try wd_unfold\);?\s*|try wd_unfold;?\s*|wd_unfold\s*(?:;|<;>)\s*")


def block_end(lines, i):
    """The end of the command starting at line `i`: the next non-empty line at column 0 (blank
    lines inside are kept if the command continues indented after them)."""
    j = i + 1
    while j < len(lines) and (not lines[j].strip() or lines[j][:1] in " \t"):
        j += 1
    while j > i + 1 and not lines[j - 1].strip():
        j -= 1
    return j


def strip_wd_unfold(lines):
    """Drop `wd_unfold` (old-only; conditions are explicit in the new design) from tactic lines;
    lines left empty are removed."""
    text = re.sub(r"\(\s*wd_unfold\s*\n\s*", "(", "\n".join(lines))
    out = []
    for l in text.split("\n") if lines else []:
        if l.strip() in ("wd_unfold", "· wd_unfold"):
            continue
        l = WD_UNFOLD_RE.sub("", l)
        # Alternatives and loops that only unfold (`| (fail_if_no_progress wd_unfold)`).
        if re.fullmatch(r"\s*\|?\s*(?:\(?(?:fail_if_no_progress|repeat'?|try)\s+)*\(?wd_unfold\)*\s*",
                        l):
            continue
        out.append(l)
    return out


def decl_after(lines, i):
    """The index and name of the declaration that the attribute at line `i` belongs to."""
    j = i + 1
    while j < len(lines):
        m = DECL_RE.match(lines[j])
        if m:
            return j, m.group("name")
        if lines[j].strip() == "noncomputable" or lines[j].startswith(("--", "@[")) \
                or not lines[j].strip():
            j += 1
            continue
        return None, None
    return None, None


def conds_attr(entry):
    """`well_defined [names] if [conds]` for a dumped `for body` definition (the attribute body,
    without `@[…]`), and the conditions that did not round-trip in the old design."""
    explicit = [b for b in entry["binders"] if b["explicit"]]
    names = [b["name"] if entry["renamed"] and re.fullmatch(r"x\d+", b["name"]) else "_"
             for b in explicit]
    while names and names[-1] == "_":
        names.pop()
    # A marker the unexpander missed (`WellDefinedDump.wdOf x`) is `well_defined% x`.
    conds = [re.sub(r"(?:@)?WellDefinedDump\.wdOf\b", "well_defined%", " ".join(c["cond"].split()))
             for c in entry["conds"]]
    # Duplicate conditions (repeated subterms of the body) only slow the checks down.
    keep = [i for i, c in enumerate(conds) if c not in conds[:i]]
    entry = dict(entry, conds=[entry["conds"][i] for i in keep])
    conds = [conds[i] for i in keep]
    head = "well_defined" + "".join(" " + n for n in names)
    if conds:
        # The conditions are the obligations of the body in the old design, so the body's
        # obligations (and those of later conditions) follow from them (`wd_conds`).
        head += " if [" + ",\n    ".join(conds) + "]\n  by all_goals try wd_conds"
    return head, [c for c, e in zip(conds, entry["conds"]) if not e["roundtrip"]]


def port_text(text, entries, rel):
    """The new-design version of the old benchmark file `text` (see `port`)."""
    lines = text.splitlines()
    used = set()

    def entry_for(short):
        cands = [e for e in entries if (e["decl"] == short or e["decl"].endswith("." + short))
                 and id(e) not in used]
        if cands:
            used.add(id(cands[0]))
            return cands[0]
        return None

    # Explicit `@[well_defined …]` tags (not `for body`) whose declaration has a check of its own:
    # the attribute moves to the check (`attribute [well_defined … by …] X`).
    explicit = {}
    for i, l in enumerate(lines):
        m = ATTR_RE.match(l)
        if m and re.match(r"well_defined\b(?! for body)", m.group("inner")) and \
                "," not in m.group("inner").split(" if ")[0]:
            j, name = decl_after(lines, i)
            if name:
                explicit[name] = (i, m.group("inner"))
    checked = {PROVE_RE.match(l).group("name") for l in lines if PROVE_RE.match(l)}
    # `for body` definitions are checked by their own attribute in the new design.
    for_body = set()
    for i, l in enumerate(lines):
        m = ATTR_RE.match(l)
        if m and "well_defined for body" in m.group("inner"):
            _, name = decl_after(lines, i)
            if name:
                for_body.add(name)
    moved = {name: attr for name, (i, attr) in explicit.items() if name in checked}
    drop_attr = {explicit[name][0] for name in moved}

    out = []
    i = 0
    while i < len(lines):
        l = lines[i]
        m = re.match(r"^import (\S+)$", l)
        if m and m.group(1) in PORT_IMPORTS:
            out.append(f"import {PORT_IMPORTS[m.group(1)]}")
            if i + 1 < len(lines) and not lines[i + 1].startswith("import "):
                out += ["", f"-- port: ported from `Archive/benchmark/{rel}` by `scripts/benchmark.py "
                        "port`; see `benchmark/README.md`."]
            i += 1
            continue
        if i in drop_attr:
            i += 1
            continue
        m = ATTR_RE.match(l)
        if m and "well_defined for body" in m.group("inner"):
            _, name = decl_after(lines, i)
            entry = entry_for(name) if name else None
            if entry is None:
                # No predicate was generated: the body has no obligations.
                out.append(l.replace("well_defined for body", "well_defined"))
            else:
                attr, bad = conds_attr(entry)
                if bad:
                    out.append("-- port: some conditions below did not re-elaborate in the old "
                               "design; check them.")
                out.append("@[" + m.group("inner").replace("well_defined for body", attr) + "]")
            i += 1
            continue
        if l.startswith("well_defined_iff"):
            j = block_end(lines, i)
            out.append("-- port: old `well_defined_iff` (its conditions are those of the definition "
                       "above now; the proof may help to prove them):")
            out += ["-- | " + x if x.strip() else "-- |" for x in lines[i:j]]
            i = j
            continue
        m = PROVE_RE.match(l)
        if m and m.group("name") in for_body:
            j = block_end(lines, i)
            out.append(f"-- port: `{m.group('name')}` is checked by its own `@[well_defined]` "
                       "attribute; the old check was:")
            out += ["-- | " + x for x in lines[i:j]]
            i = j
            continue
        if m:
            name = m.group("name")
            j = block_end(lines, i)
            attr = moved.get(name, "well_defined")
            rest = (m.group("rest") or "").strip()
            body = strip_wd_unfold(lines[i + 1:j])
            if m.group("rest") is None:
                out.append(f"attribute [{attr}] {name}")
            elif not body:
                out.append(f"attribute [{attr} by {rest}] {name}")
            else:
                first = f"attribute [{attr} by" + (f" {rest}" if rest else "")
                out.append(first)
                out += body
                out.append(f"  ] {name}")
            i = j
            continue
        out.append(l)
        i += 1
    return "\n".join(out).rstrip("\n") + "\n"


def port(suite, args):
    """`port SUITE [--force] [NAME…]`: write the new-design version `benchmark/<path>` of each
    old benchmark file, from the hand-maintained old file and the conditions of `dump`."""
    force = "--force" in args
    args = [a for a in args if a != "--force"]
    conds = REPO / ".lake" / f"{suite.name}-conds"
    new = NewDesign(suite).out
    names = args or sorted(str(p.relative_to(suite.out).with_suffix(""))
                           for p in suite.out.rglob("*.lean"))
    for n in names:
        path = new / f"{n}.lean"
        if path.exists() and not force:
            print(f"{n}.lean exists (hand-maintained), skipped; pass --force to overwrite")
            continue
        dumped = conds / f"{n}.json"
        if not dumped.exists():
            print(f"{n}: no dump, run `dump` first")
            continue
        entries = json.loads(dumped.read_text(encoding="utf-8"))
        rel = (suite.out / f"{n}.lean").relative_to(BENCH)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(port_text((suite.out / f"{n}.lean").read_text(encoding="utf-8"), entries,
                                  rel), encoding="utf-8")
        print(f"{n}.lean")


BUCKET_RE = re.compile(r"-- ((?:junk|JUNK|MISFORMALIZATION|UNRESOLVED|self-guarding|order|intended "
                       r"truncation|refactored|not refactored|tool)\b[^:]*):")


def triage_comment(lines, i):
    """The bucket of the comment block ending right above line `i` (skipping a docstring and
    attribute lines in between), or `None`."""
    j = i - 1
    while j >= 0 and lines[j].strip() == "noncomputable":
        j -= 1
    # An attribute block, possibly over several lines (`@[well_defined if [c₁,\n    c₂] …]`).
    k = j
    while k >= 0 and k > j - 40 and not lines[k].startswith("@["):
        if not lines[k][:1].isspace() and not lines[k].startswith("@[") and k != j:
            break
        k -= 1
    if k >= 0 and lines[k].startswith("@[") and "\n".join(lines[k:j + 1]).count("[") \
            == "\n".join(lines[k:j + 1]).count("]"):
        j = k - 1
    # The bucket may be anywhere in the block of comments (`-- ported: …`), a docstring and
    # `open … in` lines above the declaration.
    while j >= 0:
        line = lines[j]
        if line.rstrip().endswith("-/") and not line.startswith("--"):  # a docstring: skip it
            while j >= 0 and not lines[j].lstrip().startswith("/--"):
                j -= 1
        elif line.startswith("--"):
            if m := BUCKET_RE.match(line):
                return m.group(1)
        elif not re.match(r"(open|set_option) .* in$", line.rstrip()):
            return None
        j -= 1
    return None


def triaged(suite, args):
    """`triaged SUITE [--old] [--list]`: every failing check of the last run and the bucket of its
    triage comment (above `#well_defined_obligations X`, or above the definition `X`); lists the
    untriaged ones, and with `--list` every failing check and its bucket."""
    logs = REPO / ".lake" / suite.name
    buckets_, missing = {}, []
    for log in sorted(logs.rglob("*.log")):
        n = str(log.relative_to(logs).with_suffix(""))
        src = suite.out / f"{n}.lean"
        if not src.exists():
            continue
        lines = src.read_text(encoding="utf-8").splitlines()
        fails = {x: int(line) for line, x, _ in FAIL_RE.findall(log.read_text(encoding="utf-8"))}
        for x, line in fails.items():
            short = x.split(".")[-1]
            i = next((i for i, l in enumerate(lines)
                      if l.strip() == f"#well_defined_obligations {x}"
                      or l.strip() == f"#well_defined_obligations {short}"), None)
            if i is None:
                i = next((i for i, l in enumerate(lines) if (m := DECL_RE.match(l))
                          and m.group("name").split(".")[-1] == short), None)
            if i is None and x.startswith("fun "):
                # A failing `declare_well_defined`: triaged above the command.
                i = line - 1
            b = triage_comment(lines, i) if i is not None else None
            if b is None:
                missing.append(f"{n}: {x}")
            if "--list" in args:
                print(f"{n}\t{x}\t{b}")
            buckets_[b] = buckets_.get(b, 0) + 1
    print(sum(buckets_.values()), "failing checks:",
          ", ".join(f"{k}: {v}" for k, v in sorted(buckets_.items(), key=lambda kv: -kv[1])
                    if k))
    for m in missing:
        print("UNTRIAGED", m)


DUMP_SOURCE = REPO / "Archive" / "scripts" / "DumpConditions.lean"
DUMP_RE = re.compile(r"WD_CONDS (\{.*\})$", re.M)


def dump_one(suite, n):
    """Run a copy of the old benchmark file `n` with `#dump_wd_conditions` appended; write the
    conditions of its `for body` definitions to `.lake/<suite>-conds/<n>.json`."""
    out = REPO / ".lake" / f"{suite.name}-conds"
    copy = out / f"{n}.lean"
    copy.parent.mkdir(parents=True, exist_ok=True)
    copy.write_text((suite.out / f"{n}.lean").read_text(encoding="utf-8") + "\n"
                    + DUMP_SOURCE.read_text(encoding="utf-8") + "\n#dump_wd_conditions\n",
                    encoding="utf-8")
    log, _ = run_lean(getattr(suite, "opts", LEAN_OPTS), copy)
    (out / f"{n}.log").write_text(log, encoding="utf-8")
    entries = [json.loads(m) for m in DUMP_RE.findall(log)]
    (out / f"{n}.json").write_text(json.dumps(entries, ensure_ascii=False, indent=1),
                                   encoding="utf-8")
    bad = sum(not c["roundtrip"] for e in entries for c in e["conds"])
    return f"{n}\t{len(entries)} definitions\t{bad} conditions not round-tripping" + (
        "\tTIMEOUT" if log == "timeout" else "")


def dump(suite, args):
    """`dump SUITE [-j N] [NAME…]`: the conditions of the `for body` definitions (for `port`)."""
    jobs = 1
    if "-j" in args:
        i = args.index("-j")
        jobs, args = int(args[i + 1]), args[:i] + args[i + 2:]
    names = args or sorted(str(p.relative_to(suite.out).with_suffix(""))
                           for p in suite.out.rglob("*.lean"))
    with ThreadPoolExecutor(jobs) as pool:
        for line in pool.map(lambda n: dump_one(suite, n), names):
            print(line, flush=True)


OLD_ONLY = {"gen", "refute", "dump", "port"}


def main():
    commands = {"gen": gen, "run": run, "refute": refute, "buckets": buckets, "dump": dump,
                "port": port, "triaged": triaged}
    if len(sys.argv) < 3 or sys.argv[1] not in commands or sys.argv[2] not in SUITES:
        sys.exit(__doc__)
    cmd, args = sys.argv[1], sys.argv[3:]
    suite = SUITES[sys.argv[2]]
    # `run`, `buckets` and `triaged` act on the new design (`benchmark/`) unless `--old` is
    # given; `--new` is accepted for compatibility. The other commands act on `Archive/benchmark/`.
    old = "--old" in args or cmd in OLD_ONLY
    args = [a for a in args if a not in ("--new", "--old")]
    if not old:
        suite = NewDesign(suite)
    commands[cmd](suite, args)


if __name__ == "__main__":
    main()
