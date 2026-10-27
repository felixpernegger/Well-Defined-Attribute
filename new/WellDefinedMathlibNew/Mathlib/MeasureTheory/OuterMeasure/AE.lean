import Mathlib.MeasureTheory.OuterMeasure.AE
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.CharZero
import WellDefinedMathlibNew.Mathlib.Basic.Real.ENatENNReal
import WellDefinedMathlibNew.Mathlib.Data.EReal.Operations
import WellDefinedMathlibNew.Mathlib.Data.Set.Card
import WellDefinedMathlibNew.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.OuterMeasure.AE`

Mirror of `Mathlib.MeasureTheory.OuterMeasure.AE` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.OuterMeasure.AE`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.ae.{u_1, u_3} {α : Type u_1} {F : Type u_3} [FunLike F (Set α) ENNReal]
--|    [MeasureTheory.OuterMeasureClass F α] (μ : F) : Filter α
--|   The “almost everywhere” filter of co-null sets.
-- total

/-! ## Tags of operations not declared in this module -/
