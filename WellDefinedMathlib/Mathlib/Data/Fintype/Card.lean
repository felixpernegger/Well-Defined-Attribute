module

public import Mathlib.Data.Fintype.Card
import all Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Card
public import WellDefinedMathlib.Mathlib.Data.Fintype.Sets
public import WellDefinedMathlib.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `Mathlib.Data.Fintype.Card`

Mirror of `Mathlib.Data.Fintype.Card` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Fintype.Card`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Fintype.card.{u_3} (α : Type u_3) [Fintype α] : ℕ
--|   `card α` is the number of elements in `α`, defined when `α` is a fintype.
-- total

--| def Fintype.sumLeft.{u_3, u_4} {α : Type u_3} {β : Type u_4} [Fintype (α ⊕ β)] : Fintype α
--|   Given that `α ⊕ β` is a fintype, `α` is also a fintype. This is non-computable as it uses that
--|   `Sum.inl` is an injection, but there's no clear inverse if `α` is empty.
-- total

--| def Fintype.sumRight.{u_3, u_4} {α : Type u_3} {β : Type u_4} [Fintype (α ⊕ β)] :
--|    Fintype β
--|   Given that `α ⊕ β` is a fintype, `β` is also a fintype. This is non-computable as it uses that
--|   `Sum.inr` is an injection, but there's no clear inverse if `β` is empty.
-- total

--| def Fintype.cardEqZeroEquivEquivEmpty.{u_1} {α : Type u_1} [Fintype α] :
--|    Fintype.card α = 0 ≃ (α ≃ Empty)
--|   A `Fintype` with cardinality zero is equivalent to `Empty`.
-- total

--| def truncOfCardPos.{u_3} {α : Type u_3} [Fintype α] (h : 0 < Fintype.card α) : Trunc α
--|   A `Fintype` with positive cardinality constructively contains an element.
-- total

/-! ## Tags of operations not declared in this module -/
