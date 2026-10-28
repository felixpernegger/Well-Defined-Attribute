import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.EReal.Operations
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedOldMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.LCM : ℕ → ℕ
-- `LCM n = lcm 1 … n`; `LCM 0 = 1` is the empty lcm, documented by `LCM_of_zero`. Recursive, so
-- no `for body`.
declare_well_defined (n : ℕ) : Nat.LCM n if []

--| def Nat.evalLCM : Mathlib.Meta.Positivity.PositivityExt
-- skip: `positivity` extension

/-! ## Tags of operations not declared in this module -/
