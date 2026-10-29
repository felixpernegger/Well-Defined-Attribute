module

public import Mathlib.MeasureTheory.VectorMeasure.Integral
import all Mathlib.MeasureTheory.VectorMeasure.Integral
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.Integral`

Mirror of `Mathlib.MeasureTheory.VectorMeasure.Integral` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.VectorMeasure.Integral`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.VectorMeasure.transpose.{u_2, u_4, u_5, u_6} {X : Type u_2}
--|    {E : Type u_4} {F : Type u_5} {G : Type u_6} {mX : MeasurableSpace X}
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
--|    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F)
--|    (B : E →L[ℝ] F →L[ℝ] G) : MeasureTheory.VectorMeasure X (E →L[ℝ] G)
--|   The composition of the vector measure with the linear pairing, giving the reference vector
--|   measure.
-- total

--| def MeasureTheory.cbmApplyMeasure.{u_2, u_4, u_5, u_6} {X : Type u_2} {E : Type u_4}
--|    {F : Type u_5} {G : Type u_6} {mX : MeasurableSpace X} [NormedAddCommGroup E]
--|    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
--|    [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F) (B : E →L[ℝ] F →L[ℝ] G)
--|    (s : Set X) : E →L[ℝ] G
--|   Given a set `s`, return the continuous linear map `fun x : E ↦ B x (μ s)` (actually defined
--|   using `transpose` through `mapRange`), where the `B` is a `G`-valued bilinear form on `E × F`
--|   and `μ` is an `F`-valued vector measure. The extension of that set function through `setToFun`
--|   gives the pairing integral of `E`-valued integrable functions.
-- total

--| abbrev MeasureTheory.VectorMeasure.Integrable.{u_2, u_4, u_5} {X : Type u_2} {E : Type u_4}
--|    {F : Type u_5} {mX : MeasurableSpace X} [NormedAddCommGroup E]
--|    [NormedAddCommGroup F] (μ : MeasureTheory.VectorMeasure X F) (f : X → E) : Prop
--|   `f : X → E` is said to be integrable with respect to `μ` and `B` if it is integrable with
--|   respect to `μ.variation`.
-- total

--| abbrev MeasureTheory.VectorMeasure.IntegrableOn.{u_2, u_4, u_5} {X : Type u_2} {E : Type u_4}
--|    {F : Type u_5} {mX : MeasurableSpace X} [NormedAddCommGroup E]
--|    [NormedAddCommGroup F] (μ : MeasureTheory.VectorMeasure X F) (f : X → E)
--|    (s : Set X) : Prop
--|   `f : X → E` is said to be integrable with respect to `μ` and `B` on `s` if it is integrable
--|   with respect to the vector measure `μ.restrict s`. When `s` is measurable, this is equivalent
--|   to integrability with respect to `μ.variation.restrict s`.
-- total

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
