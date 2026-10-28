import Mathlib.MeasureTheory.Measure.Tilted
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.Gauge
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Affine.Isometry
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.Bochner.Basic
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Tilted`

Mirror of `Mathlib.MeasureTheory.Measure.Tilted` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Tilted`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.Measure.tilted.{u_1} {α : Type u_1} {mα : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) (f : α → ℝ) : MeasureTheory.Measure α
--|   Exponentially tilted measure. When `x ↦ exp (f x)` is integrable, `μ.tilted f` is the
--|   probability measure with density with respect to `μ` proportional to `exp (f x)`. Otherwise it
--|   is 0.
-- Questionable: the docstring documents "Otherwise it is 0" when `x ↦ exp (f x)` is not
-- integrable (`tilted_of_not_integrable`, `tilted_of_not_aemeasurable`), where no
-- normalisation exists.
declare_well_defined trusted {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f : α → ℝ) :
  MeasureTheory.Measure.tilted μ f if
  MeasureTheory.Integrable (fun x => Real.exp (f x)) μ

/-! ## Tags of operations not declared in this module -/
