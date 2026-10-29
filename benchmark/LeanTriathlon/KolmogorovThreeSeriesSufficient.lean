/-
Copyright (c) 2025 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä and Numina team
-/
module

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Attr.Register
public import LiveLeanTriathlonSorry.Mathlib.Analysis.Normed.Group.EventuallyEqSum
public import LiveLeanTriathlonSorry.Mathlib.Probability.Moments.Variance
public import LiveLeanTriathlonSorry.Mathlib.Probability.Moments.VarianceALittleMore
public import LiveLeanTriathlonSorry.Util.Attributes
public import LiveLeanTriathlonSorry.Mathlib.Probability.Martingale.Basic
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/KolmogorovThreeSeriesSufficient.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `KolmogorovThreeSeriesSufficient`

Mirrored from `LiveLeanTriathlonSorry/KolmogorovThreeSeriesSufficient/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

@[AMS 40]
theorem kolmogorov_three_series_sufficiency
    (X : ℕ → Ω → ℝ) (X_mble : ∀ n, Measurable (X n)) (X_indep : iIndepFun X P)
    {b : ℝ} (b_pos : 0 < b) (sum_pr_gt_finite : ∑' n, P {ω | b < |X n ω|} ≠ ∞)
    (sum_ev_indic_finite : ∃ s,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ∫ ω, ((Set.indicator {ω | |X n ω| ≤ b} (X n)) ω) ∂P)
        atTop (𝓝 s))
    (sum_var_indic_finite : ∑' n, evariance (Set.indicator {ω | |X n ω| ≤ b} (X n)) P ≠ ∞) :
    ∀ᵐ ω ∂P, ∃ s, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 s) := by sorry

#well_defined_obligations kolmogorov_three_series_sufficiency
attribute [well_defined by
  all_goals try wd_eventually
  all_goals try first | wd_arith | wd_lt_tactics
  -- The truncations are measurable and bounded by `b`, hence integrable.
  · refine Filter.Eventually.of_forall fun _ n _ => ?_
    refine ⟨inferInstance, ?_⟩
    have hm : MeasurableSet {ω | |X n ω| ≤ b} :=
      measurableSet_le (continuous_abs.measurable.comp (X_mble n)) measurable_const
    refine (integrable_const b).mono' ((X_mble n).indicator hm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ {ω | |X n ω| ≤ b}
    · simpa [Set.indicator_of_mem hω, Real.norm_eq_abs] using hω
    · simp [Set.indicator_of_notMem hω, b_pos.le]
  · exact ((X_mble n).indicator (measurableSet_le (continuous_abs.measurable.comp (X_mble n))
      measurable_const)).aestronglyMeasurable
  ] kolmogorov_three_series_sufficiency

end Main
