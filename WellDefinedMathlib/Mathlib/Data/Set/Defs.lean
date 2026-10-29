module

public import Mathlib.Data.Set.Defs
import all Mathlib.Data.Set.Defs
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Data.Set.Defs`

Mirror of `Mathlib.Data.Set.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Set.Defs`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.{u} (α : Type u) : Type u
--|   A set is a collection of elements of some type `α`.
--|
--|   Although `Set` is defined as `α → Prop`, this is an implementation detail which should not be
--|   relied on. Instead, `Set.ofPred` (also written `{x | p x}`) and membership of a set (`∈`)
--|   should be used to convert between sets and predicates.

--| def Set.ofPred.{u} {α : Type u} (p : α → Prop) : Set α
--|   Turn a predicate `p : α → Prop` into a set, also written as `{x | p x}`

--| def setOf.{u} {α : Type u} (p : α → Prop) : Set α
--|   **Alias** of `Set.ofPred`.
--|
--|   ---
--|
--|   Turn a predicate `p : α → Prop` into a set, also written as `{x | p x}`

--| def Set.Mem.{u} {α : Type u} (s : Set α) (a : α) : Prop
--|   Membership in a set

--| instance Set.instMembership.{u} {α : Type u} : Membership α (Set α)

--| def Set.Subset.{u} {α : Type u} (s₁ s₂ : Set α) : Prop
--|   The subset relation on sets. `s ⊆ t` means that all elements of `s` are elements of `t`.
--|
--|   Note that you should **not** use this definition directly, but instead write `s ⊆ t`.

--| instance Set.instLE.{u} {α : Type u} : LE (Set α)

--| instance Set.instEmptyCollection.{u} {α : Type u} : EmptyCollection (Set α)

--| def Set.univ.{u} {α : Type u} : Set α
--|   The universal set on a type `α` is the set containing all elements of `α`.
--|
--|   This is conceptually the "same as" `α` (in set theory, it is actually the same), but type
--|   theory makes the distinction that `α` is a type while `Set.univ` is a term of type `Set α`.
--|   `Set.univ` can itself be coerced to a type `↥Set.univ` which is in bijection with (but
--|   distinct from) `α`.

--| def Set.insert.{u} {α : Type u} (a : α) (s : Set α) : Set α
--|   `Set.insert a s` is the set `{a} ∪ s`.
--|
--|   Note that you should **not** use this definition directly, but instead write `insert a s`
--|   (which is mediated by the `Insert` typeclass).

--| instance Set.instInsert.{u} {α : Type u} : Insert α (Set α)

--| def Set.singleton.{u} {α : Type u} (a : α) : Set α
--|   The singleton of an element `a` is the set with `a` as a single element.
--|
--|   Note that you should **not** use this definition directly, but instead write `{a}`.

--| instance Set.instSingletonSet.{u} {α : Type u} : Singleton α (Set α)

--| def Set.union.{u} {α : Type u} (s₁ s₂ : Set α) : Set α
--|   The union of two sets `s` and `t` is the set of elements contained in either `s` or `t`.
--|
--|   Note that you should **not** use this definition directly, but instead write `s ∪ t`.

--| instance Set.instUnion.{u} {α : Type u} : Union (Set α)

--| def Set.inter.{u} {α : Type u} (s₁ s₂ : Set α) : Set α
--|   The intersection of two sets `s` and `t` is the set of elements contained in both `s` and `t`.
--|
--|   Note that you should **not** use this definition directly, but instead write `s ∩ t`.

--| instance Set.instInter.{u} {α : Type u} : Inter (Set α)

--| def Set.compl.{u} {α : Type u} (s : Set α) : Set α
--|   The complement of a set `s` is the set of elements not contained in `s`.
--|
--|   Note that you should **not** use this definition directly, but instead write `sᶜ`.

--| def Set.diff.{u} {α : Type u} (s t : Set α) : Set α
--|   The difference of two sets `s` and `t` is the set of elements contained in `s` but not in `t`.
--|
--|   Note that you should **not** use this definition directly, but instead write `s \ t`.

--| instance Set.instSDiff.{u} {α : Type u} : SDiff (Set α)

--| def Set.powerset.{u} {α : Type u} (s : Set α) : Set (Set α)
--|   `𝒫 s` is the set of all subsets of `s`.

--| def Set.image.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) : Set β
--|   The image of `s : Set α` by `f : α → β`, written `f '' s`, is the set of `b : β` such that `f
--|   a = b` for some `a ∈ s`.
-- `f` is only applied to the elements of `s`.
declare_well_defined {α β : Type*} (f : α → β) (s : Set α) :
  Set.image f s if ∀ x ∈ s, DefinedAt (f x)

--| instance Set.instFunctor.{u_1} : Functor Set

--| def Set.Nonempty.{u} {α : Type u} (s : Set α) : Prop
--|   The property `s.Nonempty` expresses the fact that the set `s` is not empty. It should be used
--|   in theorem assumptions instead of `∃ x, x ∈ s` or `s ≠ ∅` as it gives access to a nice API
--|   thanks to the dot notation.

/-! ## Tags of operations not declared in this module -/
