module

public import Init.Data.Vector.Attach
import all Init.Data.Vector.Attach
public import WellDefined
public import WellDefinedMathlib.Init.Data.Vector.Basic

/-!
# Well-definedness tags for `Init.Data.Vector.Attach`

Mirror of `Init.Data.Vector.Attach` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Vector.Attach`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Vector.pmap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} {P : α → Prop}
--|    (f : (a : α) → P a → β) (xs : Vector α n) (H : ∀ (a : α), a ∈ xs → P a) : Vector β n
--|   `O(n)`. Partial map. If `f : Π a, P a → β` is a partial function defined on `a : α` satisfying
--|   `P`, then `pmap f l h` is essentially the same as `map f l` but is defined only when all
--|   members of `l` satisfy `P`, using the proof to apply `f`.
--|
--|   We replace this at runtime with a more efficient version via the `csimp` lemma
--|   `pmap_eq_pmapImpl`.
-- total

--| def Vector.attachWith.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (P : α → Prop)
--|    (H : ∀ (x : α), x ∈ xs → P x) : Vector { x // P x } n
--|   `O(1)`. "Attach" a proof `P x` that holds for all the elements of `xs` to produce a new array
--|   with the same elements but in the type `{x // P x}`.
-- total

--| def Vector.attach.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) :
--|    Vector { x // x ∈ xs } n
--|   `O(1)`. "Attach" the proof that the elements of `xs` are in `xs` to produce a new vector with
--|   the same elements but in the type `{x // x ∈ xs}`.
-- total

--| def Vector.pmapImpl.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} {P : α → Prop}
--|    (f : (a : α) → P a → β) (xs : Vector α n) (H : ∀ (a : α), a ∈ xs → P a) : Vector β n
--|   Implementation of `pmap` using the zero-copy version of `attach`.
-- total

--| def Vector.unattach.{u_1} {n : Nat} {α : Type u_1} {p : α → Prop}
--|    (xs : Vector { x // p x } n) : Vector α n
--|   A synonym for `xs.map (·.val)`. Mostly this should not be needed by users. It is introduced as
--|   in intermediate step by lemmas such as `map_subtype`, and is ideally subsequently simplified
--|   away by `unattach_attach`.
--|
--|   If not, usually the right approach is `simp [Vector.unattach, -Vector.map_subtype]` to unfold.
-- total

/-! ## Tags of operations not declared in this module -/
