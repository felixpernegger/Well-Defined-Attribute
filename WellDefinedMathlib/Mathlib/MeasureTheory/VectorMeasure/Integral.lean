module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
import all Mathlib.MeasureTheory.VectorMeasure.Integral
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.Integral`

The tags that can first be stated in `Mathlib.MeasureTheory.VectorMeasure.Integral` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.VectorMeasure.integral.{u_2, u_4, u_5, u_6} {X : Type u_2}
--|    {E : Type u_4} {F : Type u_5} {G : Type u_6} {mX : MeasurableSpace X}
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
--|    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F)
--|    (f : X → E) (B : E →L[ℝ] F →L[ℝ] G) : G
--|   The `G`-valued integral of `E`-valued function and the `F`-valued vector measure `μ` with
--|   linear paring `B : E →L[ℝ] F →L[ℝ] G` . This is set to be `0` if `G` is not complete or if `f`
--|   is not integrable with respect to `μ.variation`. Notation `∫ᵛ x, f x ∂[B; μ]`.
--|
--|   When `μ` is `G`-valued, to get the integral in `G` of a real-valued function, take `B =
--|   ContinousLinearMap.lsmul ℝ ℝ`. Notation `∫ᵛ x, f x ∂•μ`. When `μ` is a signed measure, to get
--|   the integral in `G` of a `G`-valued function, take `B = (ContinousLinearMap.lsmul ℝ ℝ).flip`.
--|   Notation `∫ᵛ x, f x ∂<•μ`.
-- As the Bochner integral: documented `0` for incomplete `G` or non-integrable `f`
-- (`integral_of_not_completeSpace`, `integral_non_aestronglyMeasurable`).
declare_well_defined {X E F G : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F) (f : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
  MeasureTheory.VectorMeasure.integral μ f B if [CompleteSpace G, μ.Integrable f]

/-! ## Tags of operations not declared in this module -/
