module

public import Init.Data.List.Attach
import all Init.Data.List.Attach
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.Lemmas

/-!
# Well-definedness tags for `Init.Data.List.Attach`

Mirror of `Init.Data.List.Attach` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.Attach`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.pmap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {P : α → Prop}
--|    (f : (a : α) → P a → β) (l : List α) (H : ∀ (a : α), a ∈ l → P a) : List β
--|   Maps a partially defined function (defined on those terms of `α` that satisfy a predicate `P`)
--|   over a list `l : List α`, given a proof that every element of `l` in fact satisfies `P`.
--|
--|   `O(|l|)`. `List.pmap`, named for “partial map,” is the equivalent of `List.map` for such
--|   partial functions.
-- total

--| def List.attachWith.{u_1} {α : Type u_1} (l : List α) (P : α → Prop)
--|    (H : ∀ (x : α), x ∈ l → P x) : List { x // P x }
--|   “Attaches” individual proofs to a list of values that satisfy a predicate `P`, returning a
--|   list of elements in the corresponding subtype `{ x // P x }`.
--|
--|   `O(1)`.
-- total

--| def List.attach.{u_1} {α : Type u_1} (l : List α) : List { x // x ∈ l }
--|   “Attaches” the proof that the elements of `l` are in fact elements of `l`, producing a new
--|   list with the same elements but in the subtype `{ x // x ∈ l }`.
--|
--|   `O(1)`.
--|
--|   This function is primarily used to allow definitions by [well-founded recursion](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=well-founded-
--|   …
-- total

--| def List.pmapImpl.{u_1, u_2} {α : Type u_1} {β : Type u_2} {P : α → Prop}
--|    (f : (a : α) → P a → β) (l : List α) (H : ∀ (a : α), a ∈ l → P a) : List β
--|   Implementation of `pmap` using the zero-copy version of `attach`.
-- total

--| def List.unattach.{u_1} {α : Type u_1} {p : α → Prop} (l : List { x // p x }) : List α
--|   Maps a list of terms in a subtype to the corresponding terms in the type by forgetting that
--|   they satisfy the predicate.
--|
--|   This is the inverse of `List.attachWith` and a synonym for `l.map (·.val)`.
--|
--|   Mostly this should not be needed by users. It is introduced as an intermediate step by lemmas
--|   such as `map_subtype`, and is ideally subsequently simplified away by `unattach_attach`.
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
