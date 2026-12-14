module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Well-definedness tags for `Mathlib.Geometry.Euclidean.Angle.Oriented.Basic`

The tags that can first be stated in `Mathlib.Geometry.Euclidean.Angle.Oriented.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Orientation.oangle.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
--|    [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (x y : V) : Real.Angle
--|   The oriented angle from `x` to `y`, modulo `2 * π`. If either vector is 0, this is 0. See
--|   `InnerProductGeometry.angle` for the corresponding unoriented angle definition.
-- Questionable: "If either vector is 0, this is 0" is documented, but a zero vector has
-- no angle (as `Complex.arg 0`).
-- trusted: false obligation, binder `Fact (finrank ℝ V = 2)` needs `rank ℝ V < ℵ₀` (junk `finrank`)
declare_well_defined trusted {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (x y : V) :
  Orientation.oangle o x y if [x ≠ 0, y ≠ 0]

/-! ## Tags of operations not declared in this module -/
