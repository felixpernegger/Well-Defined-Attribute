module

public import Mathlib.MeasureTheory.Measure.Tilted
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Tilted`

Mirror of `Mathlib.MeasureTheory.Measure.Tilted` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.Measure.Tilted`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Measure.tilted.{u_1} {α : Type u_1} {mα : MeasurableSpace α}
--|    (μ : MeasureTheory.Measure α) (f : α → ℝ) : MeasureTheory.Measure α
--|   Exponentially tilted measure. When `x ↦ exp (f x)` is integrable, `μ.tilted f` is the
--|   probability measure with density with respect to `μ` proportional to `exp (f x)`. Otherwise it
--|   is 0.
-- Questionable: the docstring documents "Otherwise it is 0" when `x ↦ exp (f x)` is not
-- integrable (`tilted_of_not_integrable`, `tilted_of_not_aemeasurable`), where no
-- normalisation exists.
-- trusted: false obligation, the body divides by `∫ exp (f x) ∂μ`, which is `0` for `μ = 0`;
-- the junk density is then integrated against `0`, so the value `0` is honest
declare_well_defined trusted {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f : α → ℝ) :
  MeasureTheory.Measure.tilted μ f if
  MeasureTheory.Integrable (fun x => Real.exp (f x)) μ

/-! ## Tags of operations not declared in this module -/
