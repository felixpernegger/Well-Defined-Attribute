# Litt's problems: results

The one file of `benchmark/FormalConjectures/LittProblems/` (the Lam–Litt conjecture on algebraic
solutions of algebraic ODEs; source, setup and markers: `benchmark/README.md`): 4 statement checks
and 5 local definitions checked against their explicit conditions where they are declared.
`status.tsv` is the last run (`python3 scripts/benchmark.py run litt`).

**0 of the 4 statements are certified, 4 fail (`junk, benign`); 1 definition fails its own check
(`junk, self-refuting`); every failure is triaged** (a comment above the check). No statement is
false, vacuous or weaker than intended because of junk.

## Summary

| Outcome | Checks |
|---|---|
| certified statements | 0 |
| `junk, benign` statements (`ℤAdjoinInvNat 0 = ℤ = ℤAdjoinInvNat 1`) | 4 |
| failing definitions (`IsSolutionOfAlgebraicODE`, `junk, self-refuting`) | 1 |

## Notes on the checks

- **The four statements** all use `IsCoeffIntegralAdjointInvNat f N`, i.e.
  `ℤAdjoinInvNat N = ℤ[1 / N]`, whose `1 / (N : ℚ)` needs `N ≠ 0`. At `N = 0` it is
  `ℤ[0] = ℤ = ℤ[1 / 1]`, so `N = 0` adds nothing to `∃ N` and the case `N = 0` of a hypothesis is
  the case `N = 1`. This is the `junk, benign` failure of
  `omega_integrality_implies_algebraicity` and `integrality_implies_algebraicity`.
- **`IsSolutionOfAlgebraicODE`** divides `p / q` in `g = p / q` before the conjunct
  `q.eval (…) ≠ 0`, which refutes `q = 0` (`p`, `q` bound by `∃`). The condition at `q = 0` is
  independent of the arguments, so the definition fails its own check (`junk, self-refuting`).
- **`omegaSuperlinear`** (`ω p / p` for a prime `p`) is certified by its `by` block.
- `-- ported:` `PowerSeries.derivative` takes the ring implicitly in Mathlib
  (`derivative (R := ℚ)` for upstream's `derivative ℚ`).
