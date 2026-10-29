module

public import Mathlib.GroupTheory.Coset.Defs
import all Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Coset.Defs`

Mirror of `Mathlib.GroupTheory.Coset.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.GroupTheory.Coset.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def QuotientGroup.leftRel.{u_1} {α : Type u_1} [Group α] (s : Subgroup α) : Setoid α
--|   The equivalence relation corresponding to the partition of a group by left cosets of a
--|   subgroup.
-- total

--| def QuotientAddGroup.leftRel.{u_1} {α : Type u_1} [AddGroup α] (s : AddSubgroup α) :
--|    Setoid α
--|   The equivalence relation corresponding to the partition of a group by left cosets of a
--|   subgroup.
-- total

--| instance QuotientGroup.instHasQuotientSubgroup.{u_1} {α : Type u_1} [Group α] :
--|    HasQuotient α (Subgroup α)

--| instance QuotientAddGroup.instHasQuotientAddSubgroup.{u_1} {α : Type u_1} [AddGroup α] :
--|    HasQuotient α (AddSubgroup α)

--| def QuotientGroup.rightRel.{u_1} {α : Type u_1} [Group α] (s : Subgroup α) : Setoid α
--|   The equivalence relation corresponding to the partition of a group by right cosets of a
--|   subgroup.
-- total

--| def QuotientAddGroup.rightRel.{u_1} {α : Type u_1} [AddGroup α] (s : AddSubgroup α) :
--|    Setoid α
--|   The equivalence relation corresponding to the partition of a group by right cosets of a
--|   subgroup.
-- total

--| def QuotientGroup.quotientRightRelEquivQuotientLeftRel.{u_1} {α : Type u_1} [Group α]
--|    (s : Subgroup α) : Quotient (QuotientGroup.rightRel s) ≃ α ⧸ s
--|   Right cosets are in bijection with left cosets.
-- total

--| def QuotientAddGroup.quotientRightRelEquivQuotientLeftRel.{u_1} {α : Type u_1}
--|    [AddGroup α] (s : AddSubgroup α) : Quotient (QuotientAddGroup.rightRel s) ≃ α ⧸ s
--|   Right cosets are in bijection with left cosets.
-- total

--| abbrev QuotientGroup.mk.{u_1} {α : Type u_1} [Group α] {s : Subgroup α} (a : α) : α ⧸ s
--|   The canonical map from a group `α` to the quotient `α ⧸ s`.
-- total

--| abbrev QuotientAddGroup.mk.{u_1} {α : Type u_1} [AddGroup α] {s : AddSubgroup α} (a : α) :
--|    α ⧸ s
--|   The canonical map from an `AddGroup` `α` to the quotient `α ⧸ s`.
-- total

--| instance QuotientGroup.instCoeQuotientSubgroup.{u_1} {α : Type u_1} [Group α]
--|    {s : Subgroup α} : Coe α (α ⧸ s)

--| instance QuotientAddGroup.instCoeQuotientAddSubgroup.{u_1} {α : Type u_1} [AddGroup α]
--|    {s : AddSubgroup α} : Coe α (α ⧸ s)

--| def Subgroup.quotientEquivOfEq.{u_1} {α : Type u_1} [Group α] {s t : Subgroup α}
--|    (h : s = t) : α ⧸ s ≃ α ⧸ t
--|   If two subgroups `M` and `N` of `G` are equal, their quotients are in bijection.
-- total

--| def AddSubgroup.quotientEquivOfEq.{u_1} {α : Type u_1} [AddGroup α] {s t : AddSubgroup α}
--|    (h : s = t) : α ⧸ s ≃ α ⧸ t
--|   If two subgroups `M` and `N` of `G` are equal, their quotients are in bijection.
-- total

/-! ## Tags of operations not declared in this module -/
