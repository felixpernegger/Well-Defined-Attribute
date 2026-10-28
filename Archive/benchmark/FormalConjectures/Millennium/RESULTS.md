# Millennium problems (formal-conjectures): results

The 5 files of `FormalConjectures/Millennium` (formal-conjectures commit `12eb5ac3`), checked with
`prove_well_defined` against the tags of `WellDefinedOldMathlib`. The main statements are the
declarations tagged `category research …`: 25 checks. See `Archive/benchmark/README.md` for the setup;
`status.tsv` is the last run, `triage.tsv` lists every unsolved obligation.

**24 of the 25 checks succeed** (5 of them through a `sorry` for an evidently true side
condition), **1 fails**, and it is triaged. **No statement is false, vacuous or weaker than
intended because of junk.**

| Outcome | Checks |
|---|---|
| certified by `wd_discharger` alone | 19 (Navier–Stokes 4, Poincaré 9, P vs NP 5, RH 1) |
| certified with a `sorry` (BSD) | 5 |
| **certified in total** | **24** |
| `junk, self-refuting` (GRH) | 1 |
| **failing in total** | **1** |

- **BSD** (5 checks, `sorry`): `IsLFunction E L` and `IsHolomorphicLFunction E L` compare `L` with
  `E.LSeries s` on `Re s > 3/2`, and the tag of `WeierstrassCurve.LSeries` asks for
  `LSeriesSummable` there. That is the Hasse bound `|a_𝔭| ≤ 2 √N𝔭`, which gives
  `|a_n| ≤ d(n) √n` and absolute convergence on `Re s > 3/2`; not in Mathlib, so `-- sorry:` in
  each check. The other obligations (`MeromorphicAt L 1` for `meromorphicOrderAt L 1` in `Weak`,
  from `IsLFunction`) are proved. The sorry is per statement (where `E` is elliptic), not in a
  `well_defined_iff` of `IsLFunction`, whose body is checked for arbitrary Weierstrass curves.
- **GRH** (`junk, self-refuting`): `χ.LFunction s` is junk at the pole `s = 1` of `χ = 1` (level
  `1`), where Mathlib's value is `riemannZeta 1 ≠ 0` (`riemannZeta_one_ne_zero`), so the
  hypothesis `hs : χ.LFunction s = 0` excludes it (the test `implies_riemannHypothesis` relies on
  exactly this).

## Sorries

One reason, in all 5 BSD checks: absolute convergence of the L-series of an elliptic curve over a
number field on `Re s > 3/2` (Hasse bound).
