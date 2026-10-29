module

public import Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Fintype.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Filter
public import WellDefinedMathlib.Mathlib.Order.Lex

/-!
# Well-definedness tags for `Mathlib.Data.Fintype.Defs`

Mirror of `Mathlib.Data.Fintype.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Fintype.Defs`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.univ.{u_1} {α : Type u_1} [Fintype α] : Finset α
--|   `univ` is the universal finite set of type `Finset α` implied from the assumption `Fintype α`.
-- total

--| def Fintype.subtype.{u_1} {α : Type u_1} {p : α → Prop} (s : Finset α)
--|    (H : ∀ (x : α), x ∈ s ↔ p x) : Fintype { x // p x }
--|   Given a predicate that can be represented by a finset, the subtype associated to the predicate
--|   is a fintype.
-- total

--| def Fintype.ofFinset.{u_1} {α : Type u_1} {p : Set α} (s : Finset α)
--|    (H : ∀ (x : α), x ∈ s ↔ x ∈ p) : Fintype ↑p
--|   Construct a fintype from a finset with the same elements.
-- total

--| instance Bool.fintype : Fintype Bool

--| instance Ordering.fintype : Fintype Ordering

--| instance OrderDual.fintype.{u_3} (α : Type u_3) [Fintype α] : Fintype αᵒᵈ

--| instance Lex.fintype.{u_3} (α : Type u_3) [Fintype α] : Fintype (Lex α)

/-! ## Tags of operations not declared in this module -/
