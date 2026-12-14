module

public import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm`

The tags that can first be stated in `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.LCM : ℕ → ℕ
-- `LCM n = lcm 1 … n`; `LCM 0 = 1` is the empty lcm, documented by `LCM_of_zero`. Recursive, so
-- no `for body`.
declare_well_defined (n : ℕ) : Nat.LCM n if []

/-! ## Tags of operations not declared in this module -/
