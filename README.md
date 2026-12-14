# WellDefined

A Lean 4 library for **well-definedness conditions**. Mathlib makes partial functions total by
returning junk values outside their natural domain (`x / 0 = 0`, `riemannZeta 1`, `sSup ∅`), so a
statement can be type-correct and still not say what was meant. This library records where a
function is meaningful, turns a statement into the obligations it must satisfy to never evaluate a
function on junk, and turns their proofs into kernel-checked certificates.

```lean
import Mathlib
import WellDefined
open WellDefined

declare_well_defined (a b : ℕ) : a / b if b ≠ 0

@[well_defined]   -- checks the statement, adds the certificate `div_mul_le.well_defined`
theorem div_mul_le (a b : ℕ) (hb : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b

@[well_defined if n ≠ 0]   -- the conditions of a definition, checked against its value
def half (m n : ℕ) : ℕ := m / n / 2
```

Without `hb`, the check of `div_mul_le` fails with the unsolved obligation `b ≠ 0`; a use of
`half m n` has the obligation `n ≠ 0`.

## How it works

- **Conditions.** `@[well_defined if [c₁, …] by tac] def f …` states when `f` is well defined, and
  checks the claim where `f` is declared: its type, its conditions and its value must be well
  defined assuming the conditions. `declare_well_defined (xs) : p if [cs] by tac` does the same
  for a term pattern `p` of another module (a function of Mathlib, notation, an instance); it is
  checked against the value of `p`, and `declare_well_defined trusted …` skips the check.
- **Statements.** `@[well_defined]` on a theorem, or `attribute [well_defined by tac] X` after it,
  checks its statement and adds the certificate `X.well_defined`. `#well_defined_obligations X`
  prints the obligations that do not follow from the hypotheses.
- **Untagged means total.** A definition without a tag is always well defined. This is justified
  unless it uses a term whose tag has conditions, and then a linter asks for a tag: only
  definitions that use partial functions need one. Further linters report trusted tags, tags that
  take conditions away from more general ones, and checks that rely on unchecked definitions.
- **Proofs.** Obligations are closed by `grind`; what it leaves is proved with `by`. A failing
  check is an error that lists the remaining obligations, and adds no certificate.

`Playground.lean` is a tutorial by example (no Mathlib, it checks in seconds).
`doc/well_defined.pdf` (4 pages) describes the semantics by edge case: what is checked, what is
assumed, and what a passing check does not say.

## Layout

| Path | What |
|---|---|
| `WellDefined/` | the library: patterns, the checker, the attribute, the linters. It does not import Mathlib |
| `WellDefinedTest/` | its tests (`#guard_msgs`) |
| `Playground.lean`, `doc/` | tutorial and semantics |
| `WellDefinedMathlib/` | the tags for Mathlib, core (`Init`) and the vendored libraries: 656 tags in 286 modules, one module per tagged module (`WellDefinedMathlib.Mathlib.Data.Nat.Log` holds the tags of `Mathlib.Data.Nat.Log`). `Questionable/` lists the tags that are judgement calls |
| `benchmark/` | miniF2F, LeanTriathlon and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), one file per problem, with the results (`benchmark/README.md`) |
| `scripts/` | `mirror.py` (maintains `WellDefinedMathlib/`), `benchmark.py` (runs the benchmarks) |
| `vendor/` | the support libraries of the benchmarks (`vendor/README.md`) |

## Building

Lean and Mathlib `v4.36.0` (`lean-toolchain`, `lakefile.toml`).

```sh
lake build                                # the library (no Mathlib, seconds)
lake env lean -Dpp.unicode.fun=true WellDefinedTest/Basic.lean   # one test file
lake exe cache get                        # Mathlib, for everything below
python3 scripts/mirror.py build           # the tags for Mathlib, one module at a time (~40 min)
lake test                                 # all tests
```

`lake env lean` ignores the options of the lakefile, and the expected messages of the tests use
`↦`, hence the `-D`. A Lean process that imports Mathlib needs several GB of memory:
`mirror.py build` therefore builds one module at a time, where a plain
`lake build WellDefinedMathlib` would build many in parallel.

To use the tags in a file of your own, `import WellDefined` and `import WellDefinedMathlib` (all
tags), or only the modules of `WellDefinedMathlib` you need.

## Tags for Mathlib

A tag lives in the mirror module of the first module in which it can be stated; the imports of
the mirror modules follow those of Mathlib, so importing the mirror of a module gives the tags of
everything that module imports. `scripts/mirror.py` maintains this (`sync`, `check`, `bump`; see
its `--help`), and `mirror.py untagged` lists the definitions of Mathlib that use tagged terms and
have no tag themselves, i.e. the ones that still need one.

The tags are restrictive on purpose: if the docstring of a function does not say what an edge
case means, the edge case is tagged. The 77 tags marked `trusted` are the trust base: their
conditions are stated, not checked (an operation of a class has no value to check; some checks
would need real mathematics).

## Benchmarks

Every main statement of three benchmarks is checked, and every failure is triaged by hand
(`benchmark/README.md` has the sources, the setup and the meaning of the verdicts; each collection
has a `RESULTS.md`).

| Benchmark | Checked | Result of the last full run |
|---|---|---|
| miniF2F (v1 and v2s) | 488 statements, twice | 39 statements fail in v1, 59 in v2s; 19 misformalizations found through junk values |
| LeanTriathlon | 111 problems | 98 certified, 13 fail |
| formal-conjectures (16 collections) | 1297 files | 837 certified, 460 with a failing check |

A failing check is a use of a junk value, not necessarily a mistake: most are benign (a degenerate
case, an unused value, an intended truncation). The results files say for each which it is.

## License

Apache License 2.0, see `LICENSE`. The vendored libraries (`vendor/README.md`) and the problems of
the benchmarks (`benchmark/README.md`, "Sources") are modified copies of third-party work; both
files name the sources, their copyright holders and their licenses (Apache 2.0, and MIT for
miniF2F v1).
