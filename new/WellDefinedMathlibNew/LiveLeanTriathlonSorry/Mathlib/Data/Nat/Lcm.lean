import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlibNew.Mathlib.Data.EReal.Operations
import WellDefinedMathlibNew.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlibNew.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedMathlibNew.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm` (see `old/scripts/mirror.py`). The imports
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
