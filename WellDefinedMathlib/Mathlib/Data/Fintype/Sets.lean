module

public import Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Fintype.Sets
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image

/-!
# Well-definedness tags for `Mathlib.Data.Fintype.Sets`

Mirror of `Mathlib.Data.Fintype.Sets` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Fintype.Sets`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.toFinset.{u_1} {α : Type u_1} (s : Set α) [Fintype ↑s] : Finset α
--|   Construct a finset enumerating a set `s`, given a `Fintype` instance.
-- total

--| def Set.decidableMemOfFintype.{u_1} {α : Type u_1} [DecidableEq α] (s : Set α)
--|    [Fintype ↑s] (a : α) : Decidable (a ∈ s)
--|   Membership of a set with a `Fintype` instance is decidable.
--|
--|   Using this as an instance leads to potential loops with `Subtype.fintype` under certain
--|   decidability assumptions, so it should only be declared a local instance.
-- total

--| instance Finset.fintypeCoeSort.{u} {α : Type u} (s : Finset α) : Fintype ↥s

--| instance List.Subtype.fintype.{u_1} {α : Type u_1} [DecidableEq α] (l : List α) :
--|    Fintype { x // x ∈ l }

--| instance Multiset.Subtype.fintype.{u_1} {α : Type u_1} [DecidableEq α] (s : Multiset α) :
--|    Fintype { x // x ∈ s }

--| instance Finset.Subtype.fintype.{u_1} {α : Type u_1} (s : Finset α) : Fintype ↥s

--| instance FinsetCoe.fintype.{u_1} {α : Type u_1} (s : Finset α) : Fintype ↑↑s

--| instance «Prop».fintype : Fintype Prop

--| instance Subtype.fintype.{u_1} {α : Type u_1} (p : α → Prop) [DecidablePred p] [Fintype α] :
--|    Fintype { x // p x }

--| def setFintype.{u_1} {α : Type u_1} [Fintype α] (s : Set α)
--|    [DecidablePred fun x ↦ x ∈ s] : Fintype ↑s
--|   A set on a fintype, when coerced to a type, is a fintype.
-- total

--| def Fintype.finsetEquivSet.{u_1} {α : Type u_1} [Fintype α] : Finset α ≃ Set α
--|   Given `Fintype α`, `finsetEquivSet` is the equiv between `Finset α` and `Set α`. (All sets on
--|   a finite type are finite.)
-- total

--| def Fintype.finsetOrderIsoSet.{u_1} {α : Type u_1} [Fintype α] : Finset α ≃o Set α
--|   Given a fintype `α`, `finsetOrderIsoSet` is the order isomorphism between `Finset α` and `Set
--|   α` (all sets on a finite type are finite).
-- total

/-! ## Tags of operations not declared in this module -/
