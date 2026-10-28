import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlibNew.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Operator.Mul
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Aleph
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic`

Mirror of `Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def InnerProductGeometry.angle.{u_1} {V : Type u_1} [NormedAddCommGroup V]
--|    [InnerProductSpace ℝ V] (x y : V) : ℝ
--|   The undirected angle between two vectors. If either vector is 0, this is π/2. See
--|   `Orientation.oangle` for the corresponding oriented angle definition.
-- Questionable: the docstring documents `π / 2` if either vector is `0`;
-- the zero vector spans no direction, so there is no angle.
declare_well_defined trusted {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) :
  InnerProductGeometry.angle x y if [x ≠ 0, y ≠ 0]

/-! ## Tags of operations not declared in this module -/
