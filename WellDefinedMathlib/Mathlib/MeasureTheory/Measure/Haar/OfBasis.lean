module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import all Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Prod

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.Haar.OfBasis`

Mirror of `Mathlib.MeasureTheory.Measure.Haar.OfBasis` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Measure.Haar.OfBasis`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def parallelepiped.{u_1, u_3} {ι : Type u_1} {E : Type u_3} [Fintype ι] [AddCommGroup E]
--|    [Module ℝ E] (v : ι → E) : Set E
--|   The closed parallelepiped spanned by a finite family of vectors.
-- total

--| def Module.Basis.parallelepiped.{u_1, u_3} {ι : Type u_1} {E : Type u_3} [Fintype ι]
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis ι ℝ E) :
--|    TopologicalSpace.PositiveCompacts E
--|   The parallelepiped spanned by a basis, as a compact set with nonempty interior.
-- total

--| def Module.Basis.addHaar.{u_5, u_6} {ι : Type u_5} {E : Type u_6} [Fintype ι]
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
--|    (b : Module.Basis ι ℝ E) : MeasureTheory.Measure E
--|   The Lebesgue measure associated to a basis, giving measure `1` to the parallelepiped spanned
--|   by the basis.
-- A basis indexed by a `Fintype` makes `E` finite-dimensional.
-- total

--| instance measureSpaceOfInnerProductSpace.{u_3} {E : Type u_3} [NormedAddCommGroup E]
--|    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
--|    MeasureTheory.MeasureSpace E

--| instance Real.measureSpace : MeasureTheory.MeasureSpace ℝ

/-! ## Tags of operations not declared in this module -/
