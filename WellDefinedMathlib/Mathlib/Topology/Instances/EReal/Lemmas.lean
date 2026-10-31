module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Algebra.Ring.CharZero
public import WellDefinedMathlib.Mathlib.Basic.Real.ENatENNReal
public import WellDefinedMathlib.Mathlib.Data.EReal.Inv
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.GroupTheory.Subgroup.Center
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.Topology.Instances.EReal.Lemmas`

Mirror of `Mathlib.Topology.Instances.EReal.Lemmas` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Topology.Instances.EReal.Lemmas`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def EReal.neBotTopHomeomorphReal : ↑{⊥, ⊤}ᶜ ≃ₜ ℝ
--|   The set of finite `EReal` numbers is homeomorphic to `ℝ`.
-- total

/-! ## Tags of operations not declared in this module -/
