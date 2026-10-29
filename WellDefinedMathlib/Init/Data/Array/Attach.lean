module

public import Init.Data.Array.Attach
import all Init.Data.Array.Attach
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Lemmas

/-!
# Well-definedness tags for `Init.Data.Array.Attach`

Mirror of `Init.Data.Array.Attach` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.Attach`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Array.pmap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {P : α → Prop}
--|    (f : (a : α) → P a → β) (xs : Array α) (H : ∀ (a : α), a ∈ xs → P a) : Array β
--|   Maps a partially defined function (defined on those terms of `α` that satisfy a predicate `P`)
--|   over an array `xs : Array α`, given a proof that every element of `xs` in fact satisfies `P`.
--|
--|   `Array.pmap`, named for “partial map,” is the equivalent of `Array.map` for such partial
--|   functions.
-- total

--| def Array.attachWith.{u_1} {α : Type u_1} (xs : Array α) (P : α → Prop)
--|    (H : ∀ (x : α), x ∈ xs → P x) : Array { x // P x }
--|   “Attaches” individual proofs to an array of values that satisfy a predicate `P`, returning an
--|   array of elements in the corresponding subtype `{ x // P x }`.
--|
--|   `O(1)`.
-- total

--| def Array.attach.{u_1} {α : Type u_1} (xs : Array α) : Array { x // x ∈ xs }
--|   “Attaches” the proof that the elements of `xs` are in fact elements of `xs`, producing a new
--|   array with the same elements but in the subtype `{ x // x ∈ xs }`.
--|
--|   `O(1)`.
--|
--|   This function is primarily used to allow definitions by [well-founded recursion](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=well-founded-
--|   …
-- total

--| def Array.pmapImpl.{u_1, u_2} {α : Type u_1} {β : Type u_2} {P : α → Prop}
--|    (f : (a : α) → P a → β) (xs : Array α) (H : ∀ (a : α), a ∈ xs → P a) : Array β
--|   Implementation of `pmap` using the zero-copy version of `attach`.
-- total

--| def Array.unattach.{u_1} {α : Type u_1} {p : α → Prop} (xs : Array { x // p x }) : Array α
--|   Maps an array of terms in a subtype to the corresponding terms in the type by forgetting that
--|   they satisfy the predicate.
--|
--|   This is the inverse of `Array.attachWith` and a synonym for `xs.map (·.val)`.
--|
--|   Mostly this should not be needed by users. It is introduced as an intermediate step by lemmas
--|   such as `map_subtype`, and is ideally subsequently simplified away by `unattach_attach`.
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
