import Mathlib
import WellDefinedOld
import WellDefinedMathlib

/-! # Shared setup of the benchmarks

Imported by the LeanTriathlon benchmark (`old/benchmark/LeanTriathlon/`): all tags of
`WellDefinedMathlib` plus extensions of `wd_discharger` for side conditions that `grind` misses. The
first two are copied from the miniF2F files (`old/benchmark/MiniF2F/`), which keep their own copy.
-/

/-- Numeric side conditions (`Real.log 2 ≠ 0`, `0 < √3`, …) that `grind` does not close. -/
macro_rules
  | `(tactic| wd_discharger) =>
    `(tactic| first | positivity | (norm_num at *; done) | (norm_num [*] at *; done))

/-- Hypothesis-aware arithmetic that `grind` misses: `∧`-hypotheses, `Finset` membership, casts. -/
macro_rules
  | `(tactic| wd_discharger) => `(tactic| (
      intros
      try simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_range] at *
      casesm* _ ∧ _
      first
        | omega
        | (norm_cast <;> omega)
        | (apply ne_of_gt
           first
             | positivity
             | (norm_cast <;> omega)
             | nlinarith
             | (apply Real.log_pos; first | assumption | (norm_cast <;> omega) | linarith))
        | (apply ne_of_lt; nlinarith)
        | nlinarith))
