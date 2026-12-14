module

public import Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.Analysis.Real.Sqrt`

The tags that can first be stated in `Mathlib.Analysis.Real.Sqrt` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.sqrt (x : ℝ) : ℝ
--|   The square root of a real number. This returns 0 for negative inputs.
--|
--|   This has notation `√x`. Note that `√x⁻¹` is parsed as `√(x⁻¹)`.
declare_well_defined (x : ℝ) : Real.sqrt x if 0 ≤ x

/-! ## Tags of operations not declared in this module -/
