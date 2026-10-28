# Millennium problems in the new design: results

The 5 files of `Archive/benchmark/FormalConjectures/Millennium/`, ported to the new design
(`benchmark/README.md`): 25 statement checks, and the 9 local definitions checked against
their explicit conditions where they are declared, 34 checks. `status.tsv` is the last run.

**24 of the 25 statements are certified (5 through a `sorry`), 1 fails; all 9 definitions are
certified; the failure is triaged.** The same verdicts as old. No statement is false, vacuous or
weaker than intended because of junk.

## Differences from the old design

No verdict changed.

| Check | old → new | Why |
|---|---|---|
| `IsLFunction`, `IsHolomorphicLFunction` (BSD) | – | their dumped conditions included a trivial `… → ∀ s, (2 : ℝ) ≠ 0` (twice); dropped (`-- port:`). The real condition, `LSeriesSummable` of `E.LFunction` on `Re s > 3/2`, is explicit now and is what the 5 BSD statements prove (with the old `sorry`). |
| the 5 BSD statements | certified with `sorry` → the same | the proof term `⟨fun _ _ => two_ne_zero, fun _ _ _ => sorry⟩` became `sorry` per obligation (the conjunction is split); `Weak` additionally proves `IsLFunction E L → MeromorphicAt L 1` (`h.1 1`), as in old. |

## Summary

| Outcome | Statements | Definitions |
|---|---|---|
| certified by `wd_discharger` alone (Navier–Stokes 4, Poincaré 9, P vs NP 5, RH 1) | 19 | 9 |
| certified with a `sorry` (BSD) | 5 | 0 |
| **certified** | **24** | **9** |
| `junk, self-refuting` (GRH: `χ.LFunction 1` is `riemannZeta 1 ≠ 0`) | 1 | 0 |
| **failing** | **1** | **0** |

## Sorries

One reason, in all 5 BSD checks (as in old): absolute convergence of the L-series of an elliptic
curve over a number field on `Re s > 3/2` (Hasse bound).
