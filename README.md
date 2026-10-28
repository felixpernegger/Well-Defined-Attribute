# WellDefined

A Lean 4 / Mathlib library for tracking **well-definedness conditions**. Mathlib makes partial
functions total by returning junk values outside their natural domain (`x / 0 = 0`,
`riemannZeta 1`, `sSup ∅`). This library records on which arguments a function is meaningful,
generates the obligations a statement must satisfy to never evaluate a function on junk, and turns
their proofs into kernel-checked certificates.

```lean
declare_well_defined (a b : ℕ) : a / b if [b ≠ 0]

@[well_defined]   -- checks the statement, adds the certificate `div_mul_le.well_defined`
theorem div_mul_le (a b : ℕ) (hb : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b
```

Without `hb`, the check fails with the unsolved obligation `b ≠ 0`. `Playground.lean` is a
tutorial by example.

## Layout

The design being developed lives at the top level:

- `WellDefined/` (library), `WellDefinedTest/` (tests), `Playground.lean` (tutorial by example).
- `WellDefinedMathlib/` — well-definedness tags for Mathlib, core and the vendored libraries,
  one module per mirrored module (maintained with `scripts/mirror.py`).
- `benchmark/` — miniF2F, LeanTriathlon and
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), one file per problem.
- `WellDefinedConjectures/` — 50 open number-theory conjectures from formal-conjectures.
- `vendor/` — vendored support libraries of the benchmarks (`vendor/README.md`).

`Archive/` holds the design before it (`WellDefinedOld`, `WellDefinedOldTest`, its Mathlib tags
`WellDefinedOldMathlib` and benchmarks, `AUDIT.md`); it is frozen and kept for reference. Both
designs use the namespace `WellDefined` and the same command names, so a file imports one of them,
never both.

## Building and testing

```sh
lake build                      # both core libraries (no Mathlib imports, seconds)
lake test                       # the tests of WellDefined
lake build WellDefinedOldTest   # the tests of Archive/
lake env lean -Dpp.unicode.fun=true WellDefinedTest/Basic.lean   # a single test file
```

The conjecture library and some test files import Mathlib; build them one at a time.

## Repository setup on GitHub

For the GitHub Actions workflows in `.github/workflows` (CI and documentation on GitHub Pages):

- Under **Settings → Actions → General**, allow GitHub Actions to create and approve pull requests.
- Under **Settings → Pages**, set the source to "GitHub Actions".
