import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Sym.Sym2
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.WithDensityVec`

Mirror of `Mathlib.MeasureTheory.VectorMeasure.WithDensityVec` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.VectorMeasure.WithDensityVec`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.VectorMeasure.withDensity.{u_1, u_2, u_3, u_4} {X : Type u_1}
--|    {E : Type u_2} {F : Type u_3} {G : Type u_4} {mX : MeasurableSpace X}
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
--|    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F)
--|    (f : X → E) (B : E →L[ℝ] F →L[ℝ] G) : MeasureTheory.VectorMeasure X G
--|   The vector measure with density `f` with respect to a vector measure `μ`, associating to a
--|   measurable set the mass `∫ᵛ x in s, f x ∂[B; μ]`. If `f` is not integrable, we use the junk
--|   value `0`.
declare_well_defined {X E F G : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X F) (f : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
    μ.withDensity f B if μ.Integrable f

/-! ## Tags of operations not declared in this module -/
