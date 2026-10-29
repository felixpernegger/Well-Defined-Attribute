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
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Real.StarOrdered
public import Mathlib.Probability.BorelCantelli
public import LiveLeanTriathlonSorry.Mathlib.Analysis.Normed.Group.EventuallyEqSum
public import LiveLeanTriathlonSorry.Mathlib.Probability.Moments.VarianceALittleMore
public import LiveLeanTriathlonSorry.Util.Attributes
public import Mathlib.Tactic.Attr.Register
public import LiveLeanTriathlonSorry.Mathlib.Probability.Moments.Variance
public import LiveLeanTriathlonSorry.Mathlib.Probability.Martingale.Basic
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/KolmogorovThreeSeriesNecessary.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `KolmogorovThreeSeriesNecessary`

Mirrored from `LiveLeanTriathlonSorry/KolmogorovThreeSeriesNecessary/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

-- ported: the upstream file imports `LiveLeanTriathlonSorry.KolmogorovThreeSeriesSufficient.All`; its imports are inlined above.

section Main

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

@[AMS 40]
theorem kolmogorov_three_series_necessity
    (X : ℕ → Ω → ℝ) (X_mble : ∀ n, Measurable (X n)) (X_indep : iIndepFun X P)
    (X_sum_ae : ∀ᵐ ω ∂P, ∃ s, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 s))
    {b : ℝ} (b_pos : 0 < b) :
    (∑' n, P {ω | b < |X n ω|} ≠ ∞) ∧
      (∃ s,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ∫ ω, ((Set.indicator {ω | |X n ω| ≤ b} (X n)) ω) ∂P)
        atTop (𝓝 s)) ∧
      (∑' n, evariance (Set.indicator {ω | |X n ω| ≤ b} (X n)) P ≠ ∞) := by sorry

#well_defined_obligations kolmogorov_three_series_necessity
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
  ] kolmogorov_three_series_necessity

end Main
