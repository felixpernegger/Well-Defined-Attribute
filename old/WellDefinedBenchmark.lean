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

/-- Side conditions of the research-level statements of LeanTriathlon that the two extensions above
miss: instances (`CompleteSpace ℝ`), sums over and subsets of finite types, `0 ≤ normSq z`, and
`0 < log n` from a lower bound on `n`, finite ranks of finite-dimensional spaces; also behind the predicates of `for body` definitions. -/
macro_rules
  | `(tactic| wd_discharger) => `(tactic| (
      intros
      try wd_unfold
      intros
      first
        | infer_instance
        | exact Summable.of_finite
        | exact Set.toFinite _
        | exact Complex.normSq_nonneg _
        | exact Module.rank_lt_aleph0 _ _
        | (simp only [Module.rank_lt_aleph0, implies_true, and_self, true_and, and_true,
            Finset.mem_univ, forall_const]; done)
        | (apply Real.log_pos; first | (norm_cast; omega) | (norm_num at *; linarith))))

/-- `extremalNumber n H` needs `H.Free ⊥`: true when `H` has the edge `0 — 1` (cycles, cliques). -/
macro_rules
  | `(tactic| wd_discharger) => `(tactic| (
      intros
      apply SimpleGraph.free_bot
      rw [ne_eq, ← SimpleGraph.edgeSet_eq_empty, ← ne_eq, ← Set.nonempty_iff_ne_empty]
      exact ⟨s(0, 1), by simp [SimpleGraph.cycleGraph_adj]⟩))

/-- Recurring side conditions of the Erdős problems: clique and independence numbers of finite
graphs (`BddAbove`), `Nat.nth Nat.Prime n` (`n < encard` of the primes), densities relative to
`univ` (`∀ᶠ b, (univ ∩ Iio b).Nonempty`). -/
macro_rules
  | `(tactic| wd_discharger) => `(tactic| (
      intros
      first
        | exact ⟨Fintype.card _, by rintro _ ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩
        | (rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]; exact ENat.natCast_lt_top _)
        | exact Filter.eventually_atTop.2 ⟨1, fun b hb => ⟨0, by simp; omega⟩⟩))

/-- Gaps found while triaging the Erdős problems: products of positive factors, `NeZero`, monic
polynomials, primes, `φ n ≤ n`. -/
macro_rules
  | `(tactic| wd_discharger) => `(tactic| (
      intros
      first
        | exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i hi => by simp at hi; omega)
        | exact Nat.pos_of_ne_zero (NeZero.ne _)
        | (apply Polynomial.Monic.ne_zero; assumption)
        | (apply Nat.Prime.ne_one; assumption)
        | exact Nat.totient_le _))
