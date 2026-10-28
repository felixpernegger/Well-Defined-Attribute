import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.Bochner.Basic
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`

Mirror of `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IntervalIntegrable.{u_3} {ε : Type u_3} [TopologicalSpace ε] [ENormedAddMonoid ε]
--|    (f : ℝ → ε) (μ : MeasureTheory.Measure ℝ) (a b : ℝ) : Prop
--|   A function `f` is called *interval integrable* with respect to a measure `μ` on an unordered
--|   interval `a..b` if it is integrable on both intervals `(a, b]` and `(b, a]`. One of these
--|   intervals is always empty, so this property is equivalent to `f` being integrable on `(min a
--|   b, max a b]`.
-- total

--| def intervalIntegral.{u_5} {E : Type u_5} [NormedAddCommGroup E] [NormedSpace ℝ E]
--|    (f : ℝ → E) (a b : ℝ) (μ : MeasureTheory.Measure ℝ) : E
--|   The interval integral `∫ x in a..b, f x ∂μ` is defined as `∫ x in Ioc a b, f x ∂μ - ∫ x in Ioc
--|   b a, f x ∂μ`. If `a ≤ b`, then it equals `∫ x in Ioc a b, f x ∂μ`, otherwise it equals `-∫ x
--|   in Ioc b a, f x ∂μ`.
-- As the Bochner integral: `0` if `f` is not integrable or `E` is not complete.
declare_well_defined trusted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (a b : ℝ)
    (μ : MeasureTheory.Measure ℝ) :
  intervalIntegral f a b μ if [CompleteSpace E, IntervalIntegrable f μ a b]

/-! ## Tags of operations not declared in this module -/
