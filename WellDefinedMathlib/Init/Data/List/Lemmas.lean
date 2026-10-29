module

public import Init.Data.List.Lemmas
import all Init.Data.List.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.BasicAux
public import WellDefinedMathlib.Init.Data.List.Control
public import WellDefinedMathlib.Init.Data.Option.Lemmas

/-!
# Well-definedness tags for `Init.Data.List.Lemmas`

Mirror of `Init.Data.List.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.Lemmas`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.foldlRecOn.{u_1, u_2, u_3} {β : Type u_1} {α : Type u_2} {motive : β → Sort u_3}
--|    (l : List α) (op : β → α → β) {b : β} :
--|    motive b →
--|      ((b : β) → motive b → (a : α) → a ∈ l → motive (op b a)) →
--|        motive (List.foldl op b l)
--|   A reasoning principle for proving propositions about the result of `List.foldl` by
--|   establishing an invariant that is true for the initial data and preserved by the operation
--|   being folded.
--|
--|   Because the motive can return a type in any sort, this function may be used to construct data
--|   as well as to prove propositions.
--|
--|   …
-- total

--| def List.foldrRecOn.{u_1, u_2, u_3} {β : Type u_1} {α : Type u_2} {motive : β → Sort u_3}
--|    (l : List α) (op : α → β → β) {b : β} :
--|    motive b →
--|      ((b : β) → motive b → (a : α) → a ∈ l → motive (op a b)) →
--|        motive (List.foldr op b l)
--|   A reasoning principle for proving propositions about the result of `List.foldr` by
--|   establishing an invariant that is true for the initial data and preserved by the operation
--|   being folded.
--|
--|   Because the motive can return a type in any sort, this function may be used to construct data
--|   as well as to prove propositions.
--|
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
