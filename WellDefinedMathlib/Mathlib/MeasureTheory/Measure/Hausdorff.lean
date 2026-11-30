module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Mathlib.MeasureTheory.Constructions.Pi
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Hausdorff`

Mirror of `Mathlib.MeasureTheory.Measure.Hausdorff` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Hausdorff`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.OuterMeasure.IsMetric.{u_2} {X : Type u_2} [EMetricSpace X]
--|    (μ : MeasureTheory.OuterMeasure X) : Prop
--|   We say that an outer measure `μ` in an (e)metric space is *metric* if `μ (s ∪ t) = μ s + μ t`
--|   for any two metric separated sets `s`, `t`.
-- total

--| def MeasureTheory.OuterMeasure.mkMetric'.pre.{u_2} {X : Type u_2} [EMetricSpace X]
--|    (m : Set X → ENNReal) (r : ENNReal) : MeasureTheory.OuterMeasure X
--|   Auxiliary definition for `OuterMeasure.mkMetric'`: given a function on sets `m : Set X →
--|   ℝ≥0∞`, returns the maximal outer measure `μ` such that `μ s ≤ m s` for any set `s` of diameter
--|   at most `r`.
-- An auxiliary definition, but with the documented meaning "the maximal outer measure `μ` with
-- `μ s ≤ m s` for `ediam s ≤ r`".
-- total

--| def MeasureTheory.OuterMeasure.mkMetric'.{u_2} {X : Type u_2} [EMetricSpace X]
--|    (m : Set X → ENNReal) : MeasureTheory.OuterMeasure X
--|   Given a function `m : Set X → ℝ≥0∞`, `mkMetric' m` is the supremum of `mkMetric'.pre m r` over
--|   `r > 0`. Equivalently, it is the limit of `mkMetric'.pre m r` as `r` tends to zero from the
--|   right.
-- total

--| def MeasureTheory.OuterMeasure.mkMetric.{u_2} {X : Type u_2} [EMetricSpace X]
--|    (m : ENNReal → ENNReal) : MeasureTheory.OuterMeasure X
--|   Given a function `m : ℝ≥0∞ → ℝ≥0∞` and `r > 0`, let `μ r` be the maximal outer measure such
--|   that `μ s ≤ m (ediam s)` whenever `ediam s < r`. Then `mkMetric m = ⨆ r > 0, μ r`.
-- total

--| def MeasureTheory.Measure.mkMetric'.{u_2} {X : Type u_2} [EMetricSpace X]
--|    [MeasurableSpace X] [BorelSpace X] (m : Set X → ENNReal) : MeasureTheory.Measure X
--|   Given a function `m : Set X → ℝ≥0∞`, `mkMetric' m` is the supremum of `μ r` over `r > 0`,
--|   where `μ r` is the maximal outer measure `μ` such that `μ s ≤ m s` for all `s`. While each `μ
--|   r` is an *outer* measure, the supremum is a measure.
-- total

--| def MeasureTheory.Measure.mkMetric.{u_2} {X : Type u_2} [EMetricSpace X]
--|    [MeasurableSpace X] [BorelSpace X] (m : ENNReal → ENNReal) : MeasureTheory.Measure X
--|   Given a function `m : ℝ≥0∞ → ℝ≥0∞`, `mkMetric m` is the supremum of `μ r` over `r > 0`, where
--|   `μ r` is the maximal outer measure `μ` such that `μ s ≤ m s` for all sets `s` that contain at
--|   least two points. While each `mkMetric'.pre` is an *outer* measure, the supremum is a measure.
-- total

--| def MeasureTheory.Measure.hausdorffMeasure.{u_2} {X : Type u_2} [EMetricSpace X]
--|    [MeasurableSpace X] [BorelSpace X] (d : ℝ) : MeasureTheory.Measure X
--|   Hausdorff measure on an (e)metric space.
-- `ℝ≥0∞`-valued for every `d : ℝ`; `∞` for too small dimensions is honest.
-- total

/-! ## Tags of operations not declared in this module -/
