module

public import Mathlib.Data.Finset.Image
import all Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Attach
public import WellDefinedMathlib.Mathlib.Data.Finset.Erase
public import WellDefinedMathlib.Mathlib.Data.Finset.Range
public import WellDefinedMathlib.Mathlib.Data.Fintype.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Image`

Mirror of `Mathlib.Data.Finset.Image` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Image`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α ↪ β) (s : Finset α) :
--|    Finset β
--|   When `f` is an embedding of `α` in `β` and `s` is a finset in `α`, then `s.map f` is the image
--|   finset in `β`. The embedding condition guarantees that there are no duplicates in the image.
-- total

--| def Finset.mapEmbedding.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α ↪ β) :
--|    Finset α ↪o Finset β
--|   Associate to an embedding `f` from `α` to `β` the order embedding that maps a finset to its
--|   image under `f`.
-- total

--| def Finset.equivMap.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α ↪ β) (s : Finset α) :
--|    ↥s ≃ ↥(Finset.map f s)
--|   A `Finset` is in bijection with its image under an `Embedding`.
-- total

--| def Finset.image.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β] (f : α → β)
--|    (s : Finset α) : Finset β
--|   `image f s` is the forward image of `s` under `f`.
-- The image only evaluates the function on the elements of the finset.
-- trusted: delegation, the body needs `DefinedAt (f x)` for all `x`, the tag gives it for `x ∈ s`
declare_well_defined trusted {α β : Type*} [DecidableEq β] (f : α → β) (s : Finset α) :
  s.image f if ∀ x ∈ s, DefinedAt (f x)

--| def Finset.filterMap.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → Option β)
--|    (s : Finset α) (f_inj : ∀ (a a' : α), ∀ b ∈ f a, b ∈ f a' → a = a') : Finset β
--|   `filterMap f s` is a combination filter/map operation on `s`. The function `f : α → Option β`
--|   is applied to each element of `s`; if `f a` is `some b` then `b` is included in the result,
--|   otherwise `a` is excluded from the resulting finset.
--|
--|   In notation, `filterMap f s` is the finset `{b : β | ∃ a ∈ s, f a = some b}`.
-- total

--| def Finset.subtype.{u_4} {α : Type u_4} (p : α → Prop) [DecidablePred p] (s : Finset α) :
--|    Finset (Subtype p)
--|   Given a finset `s` and a predicate `p`, `s.subtype p` is the finset of `Subtype p` whose
--|   elements belong to `s`.
-- total

--| def Equiv.imageFinset.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β] (e : α ≃ β)
--|    (s : Finset α) : ↥s ≃ ↥(Finset.image (⇑e) s)
--|   A `Finset` is bijective to its image under an equivalence.
--|
--|   See `Equiv.image` for the `Set` version.
-- total

--| def Equiv.finsetCongr.{u_1, u_2} {α : Type u_1} {β : Type u_2} (e : α ≃ β) :
--|    Finset α ≃ Finset β
--|   If `α` is equivalent to `β`, then `Finset α` is equivalent to `Finset β`.
--|
--|   See also `Equiv.setCongr`.
-- total

--| def Equiv.finsetSubtypeComm.{u_1} {α : Type u_1} (p : α → Prop) :
--|    Finset { a // p a } ≃ { s // ∀ a ∈ s, p a }
--|   Given a predicate `p : α → Prop`, produces an equivalence between `Finset {a : α // p a}` and
--|   `{s : Finset α // ∀ a ∈ s, p a}`.
-- total

--| def Finset.equivOfEq.{u_1} {α : Type u_1} {s t : Finset α} (h : s = t) : ↥s ≃ ↥t
--|   The subtypes corresponding to equal finsets are equivalent.
--|
--|   See also `Set.equivOfEq`.
-- total

--| def Equiv.Finset.congr.{u_1} {α : Type u_1} {s t : Finset α} (h : s = t) : ↥s ≃ ↥t
--|   **Alias** of `Finset.equivOfEq`.
--|
--|   ---
--|
--|   The subtypes corresponding to equal finsets are equivalent.
--|
--|   See also `Set.equivOfEq`.
-- total

/-! ## Tags of operations not declared in this module -/
