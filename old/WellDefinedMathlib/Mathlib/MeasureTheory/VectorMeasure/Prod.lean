import Mathlib.MeasureTheory.VectorMeasure.Prod
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Sym.Sym2
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.VectorMeasure.Prod`

Mirror of `Mathlib.MeasureTheory.VectorMeasure.Prod` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.VectorMeasure.Prod`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.VectorMeasure.prod.{u_2, u_3, u_4, u_5, u_6} {X : Type u_2}
--|    {Y : Type u_3} {E : Type u_4} {F : Type u_5} {G : Type u_6} {mX : MeasurableSpace X}
--|    {mY : MeasurableSpace Y} [NormedAddCommGroup E] [NormedSpace ℝ E]
--|    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
--|    (μ : MeasureTheory.VectorMeasure X E) (ν : MeasureTheory.VectorMeasure Y F)
--|    (B : E →L[ℝ] F →L[ℝ] G) : MeasureTheory.VectorMeasure (X × Y) G
--|   The product of two vector measures `μ` and `ν` with respect to a continuous bilinear map `B`,
--|   giving mass `B (μ s) (ν t)` to any measurable product set `s × t`. If such a measure does not
--|   exist, we use the junk value `0`.
declare_well_defined {X Y E F G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : MeasureTheory.VectorMeasure X E)
    (ν : MeasureTheory.VectorMeasure Y F) (B : E →L[ℝ] F →L[ℝ] G) :
    μ.prod ν B if MeasureTheory.VectorMeasure.HasProd μ ν B

/-! ## Tags of operations not declared in this module -/
