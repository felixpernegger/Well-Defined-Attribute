#!/usr/bin/env python3
"""Run the benchmark files of `benchmark/` (see `benchmark/README.md`).

  run SUITE [-j N] [NAME…]  run the files (all, or the given problems) with `lake env lean`, `N`
                            at a time (default 1; each process needs ~1 GB of its own besides the
                            shared Mathlib files, so `-j 3` fits in 16 GB), and update
                            `status.tsv` next to the files (logs in `.lake/benchmark/<suite>/`).
  buckets SUITE             one row per unsolved obligation of the failing problems of the last
                            run in `triage.tsv`: theorem, kind of side condition, whether
                            hypotheses are in context, and whether the statement is asymptotic.
  triaged SUITE [--list]    every failing check of the last run and the bucket of its triage
                            comment (above `#well_defined_obligations X`, or above the definition
                            `X`); lists the untriaged ones, and with `--list` every failing check.

Suites: `minif2f` (`benchmark/MiniF2F`), `leantriathlon` (`benchmark/LeanTriathlon`) and the
collections of formal-conjectures in `benchmark/FormalConjectures/`: `erdos` (`ErdosProblems`),
`wikipedia`, `green` (`GreensOpenProblems`), `arxiv`, `books`, `hilbert` (`HilbertProblems`),
`kourovka`, `litt` (`LittProblems`), `mathoverflow`, `millennium`, `quantum`
(`OpenQuantumProblems`), `optimization` (`OptimizationConstants`), `other`, `paper`, `wotw`
(`WrittenOnTheWallII`) and `oeis`. A problem in a subfolder (`Arxiv/<id>/<Name>.lean`) is named
by its path relative to the collection, without `.lean`.
"""

import fcntl
import os
import re
import signal
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
BENCH = REPO / "benchmark"
LOGS = REPO / ".lake" / "benchmark"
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


class Suite:
    """A set of benchmark files: the `.lean` files below `benchmark/<dir>`, run with the options
    `opts`."""

    def __init__(self, name, dir, opts=LEAN_OPTS):
        self.name, self.out, self.opts = name, BENCH / dir, opts
        self.logs = LOGS / name


# miniF2F runs with `autoImplicit` on, as in the original benchmark environment.
SUITES = {s.name: s for s in (
    Suite("minif2f", "MiniF2F", ["-Dpp.unicode.fun=true"]),
    Suite("leantriathlon", "LeanTriathlon"),
    *(Suite(n, f"FormalConjectures/{d}") for n, d in [
        ("erdos", "ErdosProblems"), ("wikipedia", "Wikipedia"), ("green", "GreensOpenProblems"),
        ("arxiv", "Arxiv"), ("books", "Books"), ("hilbert", "HilbertProblems"),
        ("kourovka", "Kourovka"), ("litt", "LittProblems"), ("mathoverflow", "Mathoverflow"),
        ("millennium", "Millennium"), ("quantum", "OpenQuantumProblems"),
        ("optimization", "OptimizationConstants"), ("other", "Other"), ("paper", "Paper"),
        ("wotw", "WrittenOnTheWallII"), ("oeis", "OEIS")]))}


def check(suite, n):
    """Run one benchmark file; its `status.tsv` line."""
    out, logs = suite.out, suite.logs
    log, code = run_lean(suite.opts, out / f"{n}.lean")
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
    logs = suite.logs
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


# A failing check: of a declaration `'foo'`, or of a pattern (`declare_well_defined`), whose text
# stands in for the name.
FAIL_RE = re.compile(r"^\S+:(\d+):\d+: error(?:\([^)]*\))?: could not prove that "
                     r"(?:'|the pattern\n\s*)(.+?)(?:' |\n)is well "
                     r"defined(?: assuming its conditions)?, unsolved obligations:\n(.*?)"
                     r"(?:^\(prove them with .*?\n)?(?=^\S+:\d+:\d+: |\Z)", re.M | re.S)
KINDS = [("tsum", r"Summable"),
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


def buckets(suite, args):
    """Write `triage.tsv`: one row per unsolved obligation of the failing problems."""
    status = suite.out / "status.tsv"
    rows = ["problem\ttheorem\tkind\tguarded\tasymptotic\tgoal"]
    for l in status.read_text().splitlines()[1:]:
        n, st = l.split("\t")[:2]
        if st != "fail":
            continue
        asym = asymptotic(suite.out / f"{n}.lean")
        log = (suite.logs / f"{n}.log").read_text(encoding="utf-8")
        for _, thm, block in FAIL_RE.findall(log):
            for goal in re.split(r"\n\s*\n", block.strip()):
                tgt = " ".join(goal.split("⊢", 1)[-1].split())
                a = asym.get(thm, next((v for k, v in asym.items() if k.endswith("." + thm)
                                        or thm.endswith("." + k)), False))
                rows.append("\t".join([n, thm, kind_of(goal), str(guarded(goal)).lower(),
                                       str(a).lower(), tgt[:200]]))
    (suite.out / "triage.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(len(rows) - 1, "unsolved obligations")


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
    """`triaged SUITE [--list]`: every failing check of the last run and the bucket of its
    triage comment (above `#well_defined_obligations X`, or above the definition `X`); lists the
    untriaged ones, and with `--list` every failing check and its bucket."""
    logs = suite.logs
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


def main():
    commands = {"run": run, "buckets": buckets, "triaged": triaged}
    if len(sys.argv) < 3 or sys.argv[1] not in commands or sys.argv[2] not in SUITES:
        sys.exit(__doc__)
    commands[sys.argv[1]](SUITES[sys.argv[2]], sys.argv[3:])


if __name__ == "__main__":
    main()
