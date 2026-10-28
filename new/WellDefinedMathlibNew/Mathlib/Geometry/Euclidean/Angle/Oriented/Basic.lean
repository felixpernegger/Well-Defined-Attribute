import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.InnerProductSpace.PiL2
import WellDefinedMathlibNew.Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.Geometry.Euclidean.Angle.Oriented.Basic`

Mirror of `Mathlib.Geometry.Euclidean.Angle.Oriented.Basic` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Euclidean.Angle.Oriented.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Orientation.oangle.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
--|    [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (x y : V) : Real.Angle
--|   The oriented angle from `x` to `y`, modulo `2 * π`. If either vector is 0, this is 0. See
--|   `InnerProductGeometry.angle` for the corresponding unoriented angle definition.
-- Questionable: "If either vector is 0, this is 0" is documented, but a zero vector has
-- no angle (as `Complex.arg 0`).
declare_well_defined trusted {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (x y : V) :
  Orientation.oangle o x y if [x ≠ 0, y ≠ 0]

/-! ## Tags of operations not declared in this module -/
