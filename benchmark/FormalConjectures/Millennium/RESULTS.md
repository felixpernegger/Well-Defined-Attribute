# Millennium problems: results

The 5 files of `benchmark/FormalConjectures/Millennium/` (source, setup and markers:
`benchmark/README.md`): 25 statement checks, and the 9 local definitions checked against their
explicit conditions where they are declared, 34 checks. `status.tsv` is the last run
(`python3 scripts/benchmark.py run millennium`).

**24 of the 25 statements are certified (5 through a `sorry`), 1 fails; all 9 definitions are
certified; the failure is triaged.** No statement is false, vacuous or weaker than intended because
of junk.

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (Navier–Stokes 4, Poincaré 9, P vs NP 5, RH 1) | 19 | 9 |
| certified with a `sorry` (BSD) | 5 | 0 |
| **certified** | **24** | **9** |
| `junk, self-refuting` (GRH: `χ.LFunction 1` is `riemannZeta 1 ≠ 0`) | 1 | 0 |
| **failing** | **1** | **0** |

## Notes on the checks

- **BSD** (5 statements, `sorry`): `IsLFunction E L` and `IsHolomorphicLFunction E L` compare `L`
  with `E.LSeries s` on `Re s > 3/2`, and the tag of `WeierstrassCurve.LSeries` asks for
  `LSeriesSummable` there. That is the Hasse bound `|a_𝔭| ≤ 2 √N𝔭`, which gives
  `|a_n| ≤ d(n) √n` and absolute convergence on `Re s > 3/2`; it is not in Mathlib, so each
  check has a `-- sorry:`. The sorry is per obligation of the statement (where `E` is elliptic);
  the definitions `IsLFunction` and `IsHolomorphicLFunction` are checked for arbitrary Weierstrass
  curves and pass with this condition explicit. `Weak` also proves
  `IsLFunction E L → MeromorphicAt L 1` (`h.1 1`), needed for `meromorphicOrderAt L 1`.
- **GRH** (`junk, self-refuting`): `χ.LFunction s` is junk at the pole `s = 1` of `χ = 1` (level
  `1`), where Mathlib's value is `riemannZeta 1 ≠ 0` (`riemannZeta_one_ne_zero`), so the
  hypothesis `hs : χ.LFunction s = 0` excludes it (the test `implies_riemannHypothesis` relies on
  exactly this).

## Sorries

One reason, in all 5 BSD checks: absolute convergence of the L-series of an elliptic curve over a
number field on `Re s > 3/2` (Hasse bound).
