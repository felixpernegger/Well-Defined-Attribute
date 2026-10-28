import Mathlib.MeasureTheory.OuterMeasure.AE
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.CharZero
import WellDefinedOldMathlib.Mathlib.Basic.Real.ENatENNReal
import WellDefinedOldMathlib.Mathlib.Data.EReal.Operations
import WellDefinedOldMathlib.Mathlib.Data.Set.Card
import WellDefinedOldMathlib.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.OuterMeasure.AE`

Mirror of `Mathlib.MeasureTheory.OuterMeasure.AE` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.OuterMeasure.AE`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def MeasureTheory.ae.{u_1, u_3} {α : Type u_1} {F : Type u_3} [FunLike F (Set α) ENNReal]
--|    [MeasureTheory.OuterMeasureClass F α] (μ : F) : Filter α
--|   The “almost everywhere” filter of co-null sets.
-- total

/-! ## Tags of operations not declared in this module -/
