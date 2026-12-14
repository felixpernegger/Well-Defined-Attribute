module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Complex.Trigonometric
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.Angle.tan (θ : Real.Angle) : ℝ
--|   The tangent of a `Real.Angle`.
-- `sin θ / cos θ`, as `Real.tan`.
declare_well_defined (θ : Real.Angle) : Real.Angle.tan θ if Real.Angle.cos θ ≠ 0

/-! ## Tags of operations not declared in this module -/
