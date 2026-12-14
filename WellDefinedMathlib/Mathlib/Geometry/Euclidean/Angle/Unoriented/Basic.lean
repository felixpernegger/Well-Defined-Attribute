module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic`

The tags that can first be stated in `Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def InnerProductGeometry.angle.{u_1} {V : Type u_1} [NormedAddCommGroup V]
--|    [InnerProductSpace ℝ V] (x y : V) : ℝ
--|   The undirected angle between two vectors. If either vector is 0, this is π/2. See
--|   `Orientation.oangle` for the corresponding oriented angle definition.
-- Questionable: the docstring documents `π / 2` if either vector is `0`;
-- the zero vector spans no direction, so there is no angle.
declare_well_defined {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) :
  InnerProductGeometry.angle x y if [x ≠ 0, y ≠ 0] by
  · exact mul_ne_zero (norm_ne_zero_iff.2 h_wd_1) (norm_ne_zero_iff.2 h_wd_2)
  · exact (abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)).1
  · exact (abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)).2

/-! ## Tags of operations not declared in this module -/
