import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import WellDefinedOldMathlib.Mathlib.Topology.FiberBundle.Trivialization

/-!
# Well-definedness tags for `Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation`

Mirror of `Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Orientation.rotationAux.{u_1} {V : Type u_1} [NormedAddCommGroup V]
--|    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
--|    (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) : V →ₗᵢ[ℝ] V
--|   Auxiliary construction to build a rotation by the oriented angle `θ`.
-- skip: implementation detail of `Orientation.rotation` (as documented)

--| def Orientation.rotation.{u_1} {V : Type u_1} [NormedAddCommGroup V]
--|    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
--|    (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) : V ≃ₗᵢ[ℝ] V
--|   A rotation by the oriented angle `θ`.
-- total

/-! ## Tags of operations not declared in this module -/
