module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension

/-!
# Well-definedness tags for `Mathlib.Geometry.Euclidean.Angle.Oriented.Affine`

Mirror of `Mathlib.Geometry.Euclidean.Angle.Oriented.Affine` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Euclidean.Angle.Oriented.Affine`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev EuclideanGeometry.o.{u_3, u_4, u_5} {R : Type u_3} {inst✝ : CommSemiring R}
--|    {inst✝¹ : PartialOrder R} {inst✝² : IsStrictOrderedRing R} {M : Type u_4}
--|    {inst✝³ : AddCommMonoid M} {inst✝⁴ : Module R M} {ι : Type u_5}
--|    [self : Module.Oriented R M ι] : Orientation R M ι
--|   A fixed choice of positive orientation of Euclidean space `ℝ²`
-- total

--| def EuclideanGeometry.oangle.{u_1, u_2} {V : Type u_1} {P : Type u_2}
--|    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
--|    [hd2 : Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (p₁ p₂ p₃ : P) :
--|    Real.Angle
--|   The oriented angle at `p₂` between the line segments to `p₁` and `p₃`, modulo `2 * π`. If
--|   either of those points equals `p₂`, this is 0. See `EuclideanGeometry.angle` for the
--|   corresponding unoriented angle definition.
-- Questionable: the docstring documents `0` if `p₁ = p₂` or `p₃ = p₂`; there
-- is no angle then (as `Orientation.oangle` with a zero vector).
-- trusted: false obligation, binder `Fact (finrank ℝ V = 2)` needs `rank ℝ V < ℵ₀` (junk `finrank`)
declare_well_defined trusted {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
    (p₁ p₂ p₃ : P) :
  EuclideanGeometry.oangle p₁ p₂ p₃ if [p₁ ≠ p₂, p₃ ≠ p₂]

/-! ## Tags of operations not declared in this module -/
