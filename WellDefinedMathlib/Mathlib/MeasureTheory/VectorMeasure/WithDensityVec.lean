module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.WithDensityVec`

Mirror of `Mathlib.MeasureTheory.VectorMeasure.WithDensityVec` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.VectorMeasure.WithDensityVec`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.VectorMeasure.withDensity.{u_1, u_2, u_3, u_4} {X : Type u_1}
--|    {E : Type u_2} {F : Type u_3} {G : Type u_4} {mX : MeasurableSpace X}
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
--|    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F)
--|    (f : X → E) (B : E →L[ℝ] F →L[ℝ] G) : MeasureTheory.VectorMeasure X G
--|   The vector measure with density `f` with respect to a vector measure `μ`, associating to a
--|   measurable set the mass `∫ᵛ x in s, f x ∂[B; μ]`. If `f` is not integrable, we use the junk
--|   value `0`.
-- `CompleteSpace G`: otherwise the integrals are the Bochner junk `0` (undocumented).
-- trusted: false obligation, the body needs `MeasurableSet s` and integrability on `μ.restrict s`
-- for every `s`: the guard `MeasurableSet s` of the vector measure's value is not used
declare_well_defined trusted {X E F G : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F) (f : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
    μ.withDensity f B if [CompleteSpace G, μ.Integrable f]

/-! ## Tags of operations not declared in this module -/
