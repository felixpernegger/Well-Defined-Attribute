module

public import Mathlib.Order.Interval.Multiset
import all Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.Interval.Finset.Defs

/-!
# Well-definedness tags for `Mathlib.Order.Interval.Multiset`

Mirror of `Mathlib.Order.Interval.Multiset` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.Interval.Multiset`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Multiset.Icc.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `a ≤ x` and `x ≤ b`. Basically `Set.Icc a b` as a
--|   multiset.
-- total

--| def Multiset.Ico.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `a ≤ x` and `x < b`. Basically `Set.Ico a b` as a
--|   multiset.
-- total

--| def Multiset.Ioc.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `a < x` and `x ≤ b`. Basically `Set.Ioc a b` as a
--|   multiset.
-- total

--| def Multiset.Ioo.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrder α] (a b : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `a < x` and `x < b`. Basically `Set.Ioo a b` as a
--|   multiset.
-- total

--| def Multiset.Ici.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderTop α] (a : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `a ≤ x`. Basically `Set.Ici a` as a multiset.
-- total

--| def Multiset.Ioi.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderTop α] (a : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `a < x`. Basically `Set.Ioi a` as a multiset.
-- total

--| def Multiset.Iic.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderBot α] (b : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `x ≤ b`. Basically `Set.Iic b` as a multiset.
-- total

--| def Multiset.Iio.{u_1} {α : Type u_1} [Preorder α] [LocallyFiniteOrderBot α] (b : α) :
--|    Multiset α
--|   The multiset of elements `x` such that `x < b`. Basically `Set.Iio b` as a multiset.
-- total

/-! ## Tags of operations not declared in this module -/
