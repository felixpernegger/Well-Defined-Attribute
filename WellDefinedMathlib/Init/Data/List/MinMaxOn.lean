module

public import Init.Data.List.MinMaxOn
import all Init.Data.List.MinMaxOn
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Attach
public import WellDefinedMathlib.Init.Data.Order.MinMaxOn

/-!
# Well-definedness tags for `Init.Data.List.MinMaxOn`

Mirror of `Init.Data.List.MinMaxOn` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.List.MinMaxOn`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.minOn.{u_1, u_2} {β : Type u_1} {α : Type u_2} [LE β] [DecidableLE β] (f : α → β)
--|    (l : List α) (h : l ≠ []) : α
--|   Returns an element of the non-empty list `l` that minimizes `f`. If `x`, `y` are such that `f
--|   x = f y`, it returns whichever comes first in the list.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered. The property that
--|   `List.minOn` is the first minimizer in the list is guaranteed by the lemma
--|   `List.getElem_minIdxOn`.
-- total

--| def List.maxOn.{u_1, u_2} {β : Type u_1} {α : Type u_2} [i : LE β] [DecidableLE β]
--|    (f : α → β) (l : List α) (h : l ≠ []) : α
--|   Returns an element of the non-empty list `l` that maximizes `f`. If `x`, `y` are such that `f
--|   x = f y`, it returns whichever comes first in the list.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered. The property that
--|   `List.maxOn` is the first maximizer in the list is guaranteed by the lemma
--|   `List.getElem_maxIdxOn`.
-- total

--| def List.minOn?.{u_1, u_2} {β : Type u_1} {α : Type u_2} [LE β] [DecidableLE β]
--|    (f : α → β) (l : List α) : Option α
--|   Returns an element of `l` that minimizes `f`. If `x`, `y` are such that `f x = f y`, it
--|   returns whichever comes first in the list. Returns `none` if the list is empty.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered. The property that
--|   `List.minOn?` is the first minimizer in the list is guaranteed by the lemma
--|   `List.getElem_get_minIdxOn?`
-- total

--| def List.maxOn?.{u_1, u_2} {β : Type u_1} {α : Type u_2} [i : LE β] [DecidableLE β]
--|    (f : α → β) (l : List α) : Option α
--|   Returns an element of `l` that maximizes `f`. If `x`, `y` are such that `f x = f y`, it
--|   returns whichever comes first in the list. Returns `none` if the list is empty.
--|
--|   The correctness of this function assumes `β` to be linearly pre-ordered. The property that
--|   `List.maxOn?` is the first minimizer in the list is guaranteed by the lemma
--|   `List.getElem_get_maxIdxOn?`.
-- total

/-! ## Tags of operations not declared in this module -/
