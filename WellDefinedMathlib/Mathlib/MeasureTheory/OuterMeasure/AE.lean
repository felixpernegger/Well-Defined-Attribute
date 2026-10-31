module

public import Mathlib.MeasureTheory.OuterMeasure.AE
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Algebra.Ring.CharZero
public import WellDefinedMathlib.Mathlib.Basic.Real.ENatENNReal
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.GroupTheory.Subgroup.Center
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.OuterMeasure.AE`

Mirror of `Mathlib.MeasureTheory.OuterMeasure.AE` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.MeasureTheory.OuterMeasure.AE`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.ae.{u_1, u_3} {α : Type u_1} {F : Type u_3} [FunLike F (Set α) ENNReal]
--|    [MeasureTheory.OuterMeasureClass F α] (μ : F) : Filter α
--|   The “almost everywhere” filter of co-null sets.
-- total

/-! ## Tags of operations not declared in this module -/
