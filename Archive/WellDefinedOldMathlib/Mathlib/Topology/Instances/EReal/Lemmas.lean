import Mathlib.Topology.Instances.EReal.Lemmas
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.CharZero
import WellDefinedOldMathlib.Mathlib.Basic.Real.ENatENNReal
import WellDefinedOldMathlib.Mathlib.Data.EReal.Inv
import WellDefinedOldMathlib.Mathlib.Data.Set.Card
import WellDefinedOldMathlib.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.Topology.Instances.EReal.Lemmas`

Mirror of `Mathlib.Topology.Instances.EReal.Lemmas` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Topology.Instances.EReal.Lemmas`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def EReal.neBotTopHomeomorphReal : ↑{⊥, ⊤}ᶜ ≃ₜ ℝ
--|   The set of finite `EReal` numbers is homeomorphic to `ℝ`.
-- total

/-! ## Tags of operations not declared in this module -/
