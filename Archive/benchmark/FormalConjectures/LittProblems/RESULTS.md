# Litt's problems (formal-conjectures): results

The one file of `FormalConjectures/LittProblems` (formal-conjectures commit `12eb5ac3`), the
Lam–Litt conjecture on algebraic solutions of algebraic ODEs, checked with `prove_well_defined`
against the tags of `WellDefinedOldMathlib`. The main statements are the declarations tagged
`category research …` or `textbook`: 4 checks. See `Archive/benchmark/README.md` for the setup;
`status.tsv` is the last run.

**0 of the 4 checks succeed, 4 fail**, all `junk, benign`, and **every failure is triaged** (a
comment above its check).

**No statement is false, vacuous or weaker than intended because of junk.**

| Outcome | Checks |
|---|---|
| certified | 0 |
| `junk, benign` | 4 |

All four use `IsCoeffIntegralAdjointInvNat f N`, i.e. `ℤAdjoinInvNat N = ℤ[1 / N]`, whose
`1 / (N : ℚ)` needs `N ≠ 0`. At `N = 0` it is `ℤ[0] = ℤ = ℤ[1 / 1]`, so `N = 0` adds nothing to
`∃ N` and the case `N = 0` of a hypothesis is the case `N = 1`. The two statements with
`IsSolutionOfAlgebraicODE` also divide `p / q` in `g = p / q` before the conjunct
`q.eval (…) ≠ 0`, which refutes `q = 0` (self-refuting part).

`omegaSuperlinear` (`ω p / p` for a prime `p`) has a hand-proved `well_defined_iff … if []`.

## Edits

- `-- ported:` `PowerSeries.derivative` takes the ring implicitly in Mathlib v4.35
  (`derivative (R := ℚ)` for upstream's `derivative ℚ`); this was the compile error.
