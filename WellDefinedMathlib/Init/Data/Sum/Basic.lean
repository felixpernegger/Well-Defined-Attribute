module

public import Init.Data.Sum.Basic
import all Init.Data.Sum.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool

/-!
# Well-definedness tags for `Init.Data.Sum.Basic`

Mirror of `Init.Data.Sum.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Sum.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Sum.instBEq.beq.{u_1, u_2} {α✝ : Type u_1} {β✝ : Type u_2} [BEq α✝] [BEq β✝] :
--|    α✝ ⊕ β✝ → α✝ ⊕ β✝ → Bool
-- total

--| instance Sum.instBEq.{u_1, u_2} {α✝ : Type u_1} {β✝ : Type u_2} [BEq α✝] [BEq β✝] :
--|    BEq (α✝ ⊕ β✝)

--| def Sum.isLeft.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α ⊕ β → Bool
--|   Checks whether a sum is the left injection `inl`.
-- total

--| def Sum.isRight.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α ⊕ β → Bool
--|   Checks whether a sum is the right injection `inr`.
-- total

--| def Sum.getLeft.{u_1, u_2} {α : Type u_1} {β : Type u_2} (ab : α ⊕ β) :
--|    ab.isLeft = true → α
--|   Retrieves the contents from a sum known to be `inl`.
-- total

--| def Sum.getRight.{u_1, u_2} {α : Type u_1} {β : Type u_2} (ab : α ⊕ β) :
--|    ab.isRight = true → β
--|   Retrieves the contents from a sum known to be `inr`.
-- total

--| def Sum.getLeft?.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α ⊕ β → Option α
--|   Checks whether a sum is the left injection `inl` and, if so, retrieves its contents.
-- total

--| def Sum.getRight?.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α ⊕ β → Option β
--|   Checks whether a sum is the right injection `inr` and, if so, retrieves its contents.
-- total

--| def Sum.elim.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Sort u_3} (f : α → γ)
--|    (g : β → γ) : α ⊕ β → γ
--|   Case analysis for sums that applies the appropriate function `f` or `g` after checking which
--|   constructor is present.
-- total

--| def Sum.map.{u_1, u_2, u_3, u_4} {α : Type u_1} {α' : Type u_2} {β : Type u_3}
--|    {β' : Type u_4} (f : α → α') (g : β → β') : α ⊕ β → α' ⊕ β'
--|   Transforms a sum according to functions on each type.
--|
--|   This function maps `α ⊕ β` to `α' ⊕ β'`, sending `α` to `α'` and `β` to `β'`.
-- total

--| def Sum.swap.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α ⊕ β → β ⊕ α
--|   Swaps the factors of a sum type.
--|
--|   The constructor `Sum.inl` is replaced with `Sum.inr`, and vice versa.
-- total

/-! ## Tags of operations not declared in this module -/
