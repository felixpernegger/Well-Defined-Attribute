import Mathlib.Topology.Instances.EReal.Lemmas
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.CharZero
import WellDefinedMathlibNew.Mathlib.Basic.Real.ENatENNReal
import WellDefinedMathlibNew.Mathlib.Data.EReal.Inv
import WellDefinedMathlibNew.Mathlib.Data.Set.Card
import WellDefinedMathlibNew.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.Topology.Instances.EReal.Lemmas`

Mirror of `Mathlib.Topology.Instances.EReal.Lemmas` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Topology.Instances.EReal.Lemmas`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def EReal.neBotTopHomeomorphReal : ↑{⊥, ⊤}ᶜ ≃ₜ ℝ
--|   The set of finite `EReal` numbers is homeomorphic to `ℝ`.
-- total

/-! ## Tags of operations not declared in this module -/
