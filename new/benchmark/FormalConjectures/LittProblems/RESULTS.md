# Litt's problems in the new design: results

The one file of `old/benchmark/FormalConjectures/LittProblems/` (the Lam–Litt conjecture), ported
to the new design (`new/benchmark/README.md`): 4 statement checks and 5 local definitions checked
against their explicit conditions where they are declared. `status.tsv` is the last run.

**0 of the 4 statements are certified, 4 fail (`junk, benign`); 1 definition fails its own check
(`junk, self-refuting`); every failure is triaged.** Old: 0 certified, 4 failing. No statement is
false, vacuous or weaker than intended because of junk (as in old).

## Differences from the old design

| Check | old → new | Why |
|---|---|---|
| `IsSolutionOfAlgebraicODE` (definition) | – → `junk, self-refuting` | `p / q` at `q = 0` (`p`, `q` bound by `∃`, the next conjunct `q.eval … ≠ 0` refutes `q = 0`) is independent of the arguments, so the definition fails itself. The dumped condition `∀ p q, algebraMap q ≠ 0` (false at `q = 0`) is dropped (`-- port:`). Old reported this part at the two statements using it. |
| `omega_integrality_implies_algebraicity`, `integrality_implies_algebraicity` | `junk, benign` → `junk, benign` (narrower) | still fail on `ℤ[1 / N]` at `N = 0`; triage comments updated |

`omegaSuperlinear` (`ω p / p` for a prime `p`) is certified by its `by` block (the old
`well_defined_iff`). `IsCoeffIntegralAdjointInvNat`: the dummy binder `∀ n` of its dumped
condition is dropped (`-- port:`).

## Summary

| Outcome | Checks |
|---|---|
| certified statements | 0 |
| `junk, benign` statements (`ℤAdjoinInvNat 0 = ℤ = ℤAdjoinInvNat 1`) | 4 |
| failing definitions (`IsSolutionOfAlgebraicODE`, `junk, self-refuting`) | 1 |
