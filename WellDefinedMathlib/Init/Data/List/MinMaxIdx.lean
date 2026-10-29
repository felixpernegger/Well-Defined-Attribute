module

public import Init.Data.List.MinMaxIdx
import all Init.Data.List.MinMaxIdx
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Lemmas
public import WellDefinedMathlib.Init.Data.Function
public import WellDefinedMathlib.Init.Data.List.Impl
public import WellDefinedMathlib.Init.Data.List.MinMaxOn

/-!
# Well-definedness tags for `Init.Data.List.MinMaxIdx`

Mirror of `Init.Data.List.MinMaxIdx` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.MinMaxIdx`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.minIdxOn.{u_1, u_2} {β : Type u_1} {α : Type u_2} [LE β] [DecidableLE β]
--|    (f : α → β) (xs : List α) (h : xs ≠ []) : Nat
--|   Returns the index of an element of the non-empty list `xs` that minimizes `f`. If `x`, `y` are
--|   such that `f x = f y`, it returns the index of whichever comes first in the list.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered.
-- total

--| def List.minIdxOn?.{u_1, u_2} {β : Type u_1} {α : Type u_2} [LE β] [DecidableLE β]
--|    (f : α → β) (xs : List α) : Option Nat
--|   Returns the index of an element of `xs` that minimizes `f`. If `x`, `y` are such that `f x = f
--|   y`, it returns the index of whichever comes first in the list. Returns `none` if the list is
--|   empty.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered.
-- total

--| def List.maxIdxOn.{u_1, u_2} {β : Type u_1} {α : Type u_2} [LE β] [DecidableLE β]
--|    (f : α → β) (xs : List α) (h : xs ≠ []) : Nat
--|   Returns the index of an element of the non-empty list `xs` that maximizes `f`. If `x`, `y` are
--|   such that `f x = f y`, it returns the index of whichever comes first in the list.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered.
-- total

--| def List.maxIdxOn?.{u_1, u_2} {β : Type u_1} {α : Type u_2} [LE β] [DecidableLE β]
--|    (f : α → β) (xs : List α) : Option Nat
--|   Returns the index of an element of `xs` that maximizes `f`. If `x`, `y` are such that `f x = f
--|   y`, it returns the index of whichever comes first in the list. Returns `none` if the list is
--|   empty.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered.
-- total

/-! ## Tags of operations not declared in this module -/
