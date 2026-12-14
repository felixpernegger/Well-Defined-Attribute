# Benchmarks

Do existing formalizations use junk values? Three benchmarks, 1412 files, are checked with the
`well_defined` attribute against the tags of `WellDefinedMathlib`: every main statement must be
well defined, i.e. it may only apply a partial function where the function is meaningful. A
statement that fails is triaged by hand: the junk value is harmless, or the statement does not say
what was meant.

| Benchmark | Files | What |
|---|---|---|
| `MiniF2F/` | 4 (244 problems each) | competition problems, in two versions |
| `LeanTriathlon/` | 111 | research-level theorems |
| `FormalConjectures/<Collection>/` | 1297 in 16 collections | open conjectures and known results |

Each collection has a `RESULTS.md` (the counts, every failing check and its reason, the findings),
a `status.tsv` (the last run, one line per file) and, for the larger ones, a `triage.tsv` (one row
per unsolved obligation).

## Sources

**miniF2F.** `MiniF2F/{V1,V2s}/{Valid,Test}.lean`, 244 problems each, sorted by name, in the
namespaces `MiniF2F.V1` and `MiniF2F.V2s`; each problem has a section of its own.

| Version | Source | Commit | Date | License |
|---|---|---|---|---|
| v1 | [deepseek-ai/DeepSeek-Prover-V1.5](https://github.com/deepseek-ai/DeepSeek-Prover-V1.5) `datasets/minif2f.jsonl` | `2c4ba9119eef74d0d611f494261b2c5bae98c69a` | 2024-08-16 | MIT (`MiniF2F/V1/LICENSE`) |
| v2s | [roozbeh-yz/miniF2F_v2](https://github.com/roozbeh-yz/miniF2F_v2) `datasets/miniF2F_v2s.jsonl` | `0492ceae4275794c3661b466a7effe4abd6e1237` | 2025-11-18 | Apache 2.0 |

v1 is the Lean 4 miniF2F that the miniF2F-v2 paper ("miniF2F-Lean Revisited", NeurIPS 2025)
compares against; v2s is its corrected, single-answer version. v2s swaps every `split` label
relative to v1 and openai/miniF2F, so the files use v1's labels.

**LeanTriathlon.** [project-numina/LeanTriathlon](https://github.com/project-numina/LeanTriathlon),
branch `main`, commit `2aede4209c203ae9901eff870744e4b77dc6173f` (2026-06-27), Apache 2.0: 111
theorems, all stated with `sorry`. `LeanTriathlon/<Name>.lean` is
`LiveLeanTriathlonSorry/<Name>/All.lean`. The support layer `LiveLeanTriathlonSorry/Mathlib/` is
vendored (`vendor/README.md`), and its definitions are tagged in
`WellDefinedMathlib/LiveLeanTriathlonSorry/`.

**formal-conjectures.**
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
commit `12eb5ac3` (the same as the vendored `FormalConjecturesForMathlib`), Apache 2.0. One folder
per collection, named as upstream: `ErdosProblems` (702 files), `OEIS` (225), `Wikipedia` (158),
`GreensOpenProblems` (55), `WrittenOnTheWallII` (48), `Paper` (32), `Arxiv` (30, in subfolders
`<arXiv id>/`), `Mathoverflow` (13), `Books` (9, in subfolders per book), `Other` (7), `Kourovka`
(6), `Millennium` (5), `OpenQuantumProblems` (3), `HilbertProblems` (2), `LittProblems` (1) and
`OptimizationConstants` (1). Left out: files with only test statements (`WrittenOnTheWallII/Test`,
OEIS 89026 and 105033), files that only point to another problem (Green 63 and 81), and `Subsets`
(lists of the names of other collections' problems).

**Licenses.** The problem files are modified copies of these sources and stay under the licenses
of their sources: Apache 2.0 (`LICENSE` at the top level; the files of LeanTriathlon and
formal-conjectures keep their copyright headers), and MIT for miniF2F v1 (`MiniF2F/V1/LICENSE`).
What was changed is described in the next section; the additions are under Apache 2.0.

## How a file is set up

A file keeps the text of upstream, as a module (`module`, `public import …`,
`@[expose] public section`), with these additions:

- `public import WellDefinedBenchmark` (`WellDefinedBenchmark.lean` at the top level): Mathlib,
  `WellDefined`, every tag of `WellDefinedMathlib`, and named tactics for side conditions that
  `grind` misses (`wd_arith`, `wd_lt_tactics`, `wd_free_bot`, `wd_erdos`, `wd_split`, `wd_leaves`,
  `wd_conds`). `wd_discharger` itself is plain `grind`; what it misses is proved explicitly.
  The miniF2F files import `WellDefined` and `WellDefinedMathlib` directly and extend
  `wd_discharger` locally (with `positivity`/`norm_num`, and with a hypothesis-aware chain).
- Every local `def` and `abbrev` has its conditions, `@[well_defined if [c₁, …] by tac]`
  (`@[well_defined]` if it has none), and is checked where it is declared. A recursive definition
  is tagged after it, with `attribute [well_defined if … by …] f`.
- After each main statement `X`: `#well_defined_obligations X`, which prints its obligations, and
  `attribute [well_defined by tac] X`, which checks them. The main statements are the declarations
  of `section Main` tagged `AMS` or `stacks` (LeanTriathlon), and those tagged `category research`,
  `textbook`, `undergraduate`, `graduate` or `high_school` (formal-conjectures).
- A problem that imports another problem has the other one's body inlined, without checks of its
  statements. `answer(…)` and the attributes come from the vendored `FormalConjecturesUtil`; the
  options of upstream's unvendored linters are commented out.

The miniF2F files run with `autoImplicit` on, as in the original benchmark environment (two
statements are only broken because of auto-bound variables); the others with
`autoImplicit = false`, as upstream.

## What is checked

- **A definition is checked where it is declared.** Its conditions must cover its type and its
  value; each condition may assume the earlier ones and must be well defined itself. A definition
  whose check fails is a failing check of its own, and its conditions are still required at its
  uses.
- **Junk in a constant**, or in a condition independent of the arguments (`gamma := limsup (… /
  n ^ 2)`), is reported once, at the definition, and not at the statements using it.
- **A statement** is checked against its hypotheses: an obligation that follows from them is not
  reported. The check says nothing about the proof.

## Markers

| Marker | Meaning |
|---|---|
| comment above `#well_defined_obligations X`, or above the attribute (or docstring) of a definition | triage of a failing check; its prefix is the bucket (below) |
| `attribute [well_defined by …] X`, `@[well_defined … by …]` | obligations missed by the discharger, proved by hand or with the named tactics |
| `-- sorry: …` | an evidently true but hard obligation, closed with `sorry`, with the reason |
| `-- UNRESOLVED: …` | an obligation whose truth is unclear, left failing |
| `-- ported: …` | a hand edit of upstream's text that is not a proof: a rename for the current Mathlib (`Complex.abs`, `![…]`), a name clash with `FormalConjecturesForMathlib`, a missing `:` |
| `-- port: …` | a note from the time the files were converted from an earlier design of the attribute, which had no explicit conditions on definitions; "old" in such a note refers to that design |
| `-- tool: …` | a workaround for the checker or for Lean (e.g. `import all M` for a value that `M` does not expose) |
| `-- refactored: …` | a failing statement `X` that has a junk-free reformulation `X.refactored` (certified) and a proof `X.iff_refactored : type_of% X ↔ type_of% X.refactored`; `X` itself is unchanged (LeanTriathlon) |
| `-- not refactored: …` | a failing statement without a junk-free reformulation yet, with the reason |

Buckets of a failing check:

| Bucket | Meaning |
|---|---|
| `JUNK`, `MISFORMALIZATION` | the junk changes what the statement says; the comment says whether the statement is false, vacuous or weaker than intended |
| `junk, benign` | junk only in unused values or degenerate cases (`excluding`: the junk case is excluded by what the statement is about) |
| `junk, self-refuting` | the junk value falsifies the hypothesis that contains it |
| `junk, regression` | miniF2F: a guard that v1 had and v2s dropped |
| `self-guarding` | the guard follows only from the hypothesis that uses the value |
| `order` | the guard comes after its use (a later hypothesis, conjunct or parameter) |
| `intended truncation` | `ℕ` subtraction, `/` or `%` meant as such |
| `tool` | a limitation of the checker |
| `UNRESOLVED` | the truth of the obligation is unclear |

## Running

```sh
python3 scripts/mirror.py build                          # once: the tags (about 40 min)
python3 scripts/benchmark.py run SUITE [-j 3] [NAME…]    # status.tsv; logs in .lake/benchmark/SUITE/
python3 scripts/benchmark.py buckets SUITE               # triage.tsv
python3 scripts/benchmark.py triaged SUITE [--list]      # failing checks and their buckets
```

`SUITE` is `minif2f`, `leantriathlon`, or a collection: `erdos`, `wikipedia`, `green`, `arxiv`,
`books`, `hilbert`, `kourovka`, `litt`, `mathoverflow`, `millennium`, `quantum`, `optimization`,
`other`, `paper`, `wotw`, `oeis`. A file takes about 10 s (miniF2F: 30 s and 5 GB); each process
needs about 1 GB besides the shared Mathlib files, so `-j 3` fits in 16 GB. A single file:

```sh
lake env lean -Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  benchmark/FormalConjectures/ErdosProblems/1.lean
```

(`lake env lean` ignores the options of the lakefile; miniF2F takes only `-Dpp.unicode.fun=true`.)

`status.tsv` has `pass`, `sorry` (passes with a `-- sorry:`), `fail` (a check fails), `error`
(another error), `timeout` or `crash` for each file.

## Working on a file

- A failing definition: `could not prove that 'f' is well defined assuming its conditions,
  unsolved obligations: …`. Either its conditions are too weak (add the missing one), or a proof is
  missing (`by`), or the definition contains junk: then triage it above its attribute.
- Inside `by`, the conditions are `h_wd` (or `h_wd_1`, `h_wd_2`, …), and the obligations arrive
  with their binders introduced. The block also runs on the obligations of the *conditions*, where
  `h_wd` does not exist yet: put `wd_conds` (or a tactic not mentioning `h_wd`) first, and use
  `all_goals try first | …`, so that a genuine leftover stays a `could not prove` failure instead of
  a tactic error.
- `#well_defined_obligations X` runs no discharger, so it does not say what `grind` proves; the
  error of the attribute lists the unsolved goals.
- `well_defined% (bar as)` in a condition stands for the conditions of `bar` at `as`; it is one
  conjunction, which `wd_conds` splits.
- The conditions of `sInf`/`sSup` are separate goals (`Nonempty`, `BddBelow`);
  `OrderBot.bddBelow _` closes `BddBelow` on `ℕ`.
- The types of the parameters of a definition (instance binders included) are checked from left
  to right: an upstream `variable` order can make a definition fail (`order`).
- A lemma that the check of a definition needs must come before the definition.
- An alternative of `first` that makes progress without closing its goal (`rcases … <;> simp`)
  stops `first`: end such alternatives with `done`.
- Close an obligation with `sorry` only with a reason (`-- sorry: …`); if its truth is unclear,
  mark it `-- UNRESOLVED: …` and leave it failing.
