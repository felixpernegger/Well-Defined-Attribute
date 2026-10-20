# WellDefined

A Lean 4 / Mathlib library for tracking **well-definedness conditions**. Mathlib makes partial
functions total by returning junk values outside their natural domain (`x / 0 = 0`,
`riemannZeta 1`, `sSup ∅`). This library records on which arguments a function is meaningful,
generates the obligations a statement must satisfy to never evaluate a function on junk, and turns
their proofs into kernel-checked certificates.

```lean
declare_well_defined (a b : ℕ) : a / b if [b ≠ 0]

theorem div_mul_le (a b : ℕ) (hb : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b
prove_well_defined div_mul_le        -- adds the certificate `div_mul_le.well_defined`
```

## Layout

Two designs live side by side, selected per Lake library via `srcDir` in `lakefile.toml`:

- `old/` — the original design and the one being developed: `WellDefinedOld` (library),
  `WellDefinedOldTest` (tests), `Playground.lean` (tutorial by example), `AUDIT.md`.
- `new/` — a later redesign that merges declaring and checking conditions into a single
  attribute; kept for reference. `WellDefined`, `WellDefinedTest`, `WellDefinedConjectures`
  (50 open number-theory conjectures from
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)), `Playground.lean`.

Both trees use the namespace `WellDefined` and the same command names, so a file imports one of
them, never both.

## Building and testing

```sh
lake build                      # both core libraries (no Mathlib imports, seconds)
lake test                       # the tests of old/
lake build WellDefinedTest      # the tests of new/
lake env lean -Dpp.unicode.fun=true old/WellDefinedOldTest/Basic.lean   # a single test file
```

The conjecture library and some test files import Mathlib; build them one at a time.

## Repository setup on GitHub

For the GitHub Actions workflows in `.github/workflows` (CI and documentation on GitHub Pages):

- Under **Settings → Actions → General**, allow GitHub Actions to create and approve pull requests.
- Under **Settings → Pages**, set the source to "GitHub Actions".
