module

public import Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.List.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.Multiset.Defs`

Mirror of `Mathlib.Data.Multiset.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Multiset.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Multiset.{u} (α : Type u) : Type u
--|   `Multiset α` is the quotient of `List α` by list permutation. The result is a type of finite
--|   sets with duplicates allowed.
-- total

--| def Multiset.ofList.{u_1} {α : Type u_1} : List α → Multiset α
--|   The quotient map from `List α` to `Multiset α`.
-- total

--| instance Multiset.instCoeList.{u_1} {α : Type u_1} : Coe (List α) (Multiset α)

--| def Multiset.Mem.{u_1} {α : Type u_1} (s : Multiset α) (a : α) : Prop
--|   `a ∈ s` means that `a` has nonzero multiplicity in `s`.
-- total

--| instance Multiset.instMembership.{u_1} {α : Type u_1} : Membership α (Multiset α)

--| def Multiset.Subset.{u_1} {α : Type u_1} (s t : Multiset α) : Prop
--|   `s ⊆ t` is the lift of the list subset relation. It means that any element with nonzero
--|   multiplicity in `s` has nonzero multiplicity in `t`, but it does not imply that the
--|   multiplicity of `a` in `s` is less or equal than in `t`; see `s ≤ t` for this relation.
-- total

--| instance Multiset.instHasSubset.{u_1} {α : Type u_1} : HasSubset (Multiset α)

--| instance Multiset.instHasSSubset.{u_1} {α : Type u_1} : HasSSubset (Multiset α)

--| def Multiset.Le.{u_1} {α : Type u_1} (s t : Multiset α) : Prop
--|   `s ≤ t` means that `s` is a sublist of `t` (up to permutation). Equivalently, `s ≤ t` means
--|   that `count a s ≤ count a t` for all `a`.
-- total

--| instance Multiset.instPartialOrder.{u_1} {α : Type u_1} : PartialOrder (Multiset α)

--| def Multiset.card.{u_1} {α : Type u_1} : Multiset α → ℕ
--|   The cardinality of a multiset is the sum of the multiplicities of all its elements, or simply
--|   the length of the underlying list.
-- total

--| def Multiset.pmap.{v, u_1} {α : Type u_1} {β : Type v} {p : α → Prop}
--|    (f : (a : α) → p a → β) (s : Multiset α) : (∀ a ∈ s, p a) → Multiset β
--|   Lift of the list `pmap` operation. Map a partial function `f` over a multiset `s` whose
--|   elements are all in the domain of `f`.
-- total

--| def Multiset.attach.{u_1} {α : Type u_1} (s : Multiset α) : Multiset { x // x ∈ s }
--|   "Attach" a proof that `a ∈ s` to each element `a` in `s` to produce a multiset on `{x // x ∈
--|   s}`.
-- total

--| def Multiset.decidableForallMultiset.{u_1} {α : Type u_1} {m : Multiset α} {p : α → Prop}
--|    [(a : α) → Decidable (p a)] : Decidable (∀ a ∈ m, p a)
--|   If `p` is a decidable predicate, so is the predicate that all elements of a multiset satisfy
--|   `p`.
-- total

--| def Multiset.decidableExistsMultiset.{u_1} {α : Type u_1} {m : Multiset α} {p : α → Prop}
--|    [DecidablePred p] : Decidable (∃ x ∈ m, p x)
--|   If `p` is a decidable predicate, so is the existence of an element in a multiset satisfying
--|   `p`.
-- total

--| def Multiset.Pairwise.{u_1} {α : Type u_1} (r : α → α → Prop) (m : Multiset α) : Prop
--|   `Pairwise r m` states that there exists a list of the elements s.t. `r` holds pairwise on this
--|   list.
-- total

--| def Multiset.Nodup.{u_1} {α : Type u_1} (s : Multiset α) : Prop
--|   `Nodup s` means that `s` has no duplicates, i.e. the multiplicity of any element is at most 1.
-- total

--| def Multiset.sizeOf.{u_1} {α : Type u_1} [SizeOf α] (s : Multiset α) : ℕ
--|   Defines a size for a multiset by referring to the size of the underlying list.
--|
--|   This has to be defined before the definition of `Finset`, otherwise its automatically
--|   generated `SizeOf` instance will be wrong.
-- total

--| instance Multiset.instSizeOf.{u_1} {α : Type u_1} [SizeOf α] : SizeOf (Multiset α)

/-! ## Tags of operations not declared in this module -/
