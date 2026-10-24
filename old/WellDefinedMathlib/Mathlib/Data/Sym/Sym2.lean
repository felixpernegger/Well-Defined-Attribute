import Mathlib.Data.Sym.Sym2
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Card
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Basic
import WellDefinedMathlib.Mathlib.Order.SetNotation

/-!
# Well-definedness tags for `Mathlib.Data.Sym.Sym2`

Mirror of `Mathlib.Data.Sym.Sym2` (see `old/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Sym.Sym2`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Sym2.Rel.setoid.{u} (α : Type u) : Setoid (α × α)
--|   One can use `attribute [local instance] Sym2.Rel.setoid` to temporarily make `Quotient`
--|   functionality work for `α × α`.
-- total

--| abbrev Sym2.{u} (α : Type u) : Type u
--|   `Sym2 α` is the symmetric square of `α`, which, in other words, is the type of unordered
--|   pairs.
--|
--|   It is equivalent in a natural way to multisets of cardinality 2 (see `Sym2.equivMultiset`).
-- total

--| abbrev Sym2.mk.{u_4} {α : Type u_4} (a b : α) : Sym2 α
--|   Constructor for `Sym2`. This is the quotient map `α × α → Sym2 α`.
-- total

--| def Sym2.rec.{u_1, u_4} {α : Type u_1} {motive : Sym2 α → Sort u_4}
--|    (f : (a b : α) → motive s(a, b))
--|    (h : ∀ (a b c d : α) (h : Sym2.Rel α (a, b) (c, d)), ⋯ ▸ f a b = f c d)
--|    (z : Sym2 α) : motive z
--|   Dependent recursion principle for `Sym2`. See `Quot.rec`.
-- total

--| def Sym2.recOn.{u_1, u_4} {α : Type u_1} {motive : Sym2 α → Sort u_4} (z : Sym2 α)
--|    (f : (a b : α) → motive s(a, b))
--|    (h : ∀ (a b c d : α) (h : Sym2.Rel α (a, b) (c, d)), ⋯ ▸ f a b = f c d) : motive z
--|   Dependent recursion principle for `Sym2`. See `Quot.recOn`.
-- total

--| def Sym2.hrec.{u_1, u_4} {α : Type u_1} {motive : Sym2 α → Sort u_4}
--|    (f : (a b : α) → motive s(a, b)) (h : ∀ (a b : α), f a b ≍ f b a) (z : Sym2 α) :
--|    motive z
--|   A dependent recursion principle for `Sym2` that uses heterogeneous equality.
-- total

--| abbrev Sym2.recOnSubsingleton.{u_1, u_4} {α : Type u_1} {motive : Sym2 α → Sort u_4}
--|    [∀ (a b : α), Subsingleton (motive s(a, b))] (z : Sym2 α)
--|    (f : (a b : α) → motive s(a, b)) : motive z
--|   Dependent recursion principal for `Sym2` when the target is a `Subsingleton` type. See
--|   `Quot.recOnSubsingleton`.
-- total

--| def Sym2.lift.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    { f // ∀ (a₁ a₂ : α), f a₁ a₂ = f a₂ a₁ } ≃ (Sym2 α → β)
--|   The universal property of `Sym2`; symmetric functions of two arguments are equivalent to
--|   functions from `Sym2`. Note that when `β` is `Prop`, it can sometimes be more convenient to
--|   use `Sym2.fromRel` instead.
-- total

--| def Sym2.lift₂.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} :
--|    { f //
--|        ∀ (a₁ a₂ : α) (b₁ b₂ : β),
--|          f a₁ a₂ b₁ b₂ = f a₂ a₁ b₁ b₂ ∧ f a₁ a₂ b₁ b₂ = f a₁ a₂ b₂ b₁ } ≃
--|      (Sym2 α → Sym2 β → γ)
--|   A two-argument version of `Sym2.lift`.
-- total

--| def Sym2.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) : Sym2 α → Sym2 β
--|   The functor `Sym2` is functorial, and this function constructs the induced maps.
-- total

--| def Sym2.mkEmbedding.{u_1} {α : Type u_1} (a : α) : α ↪ Sym2 α
--|   `mk a` as an embedding. This is the symmetric version of `Function.Embedding.sectL`.
-- total

--| def Function.Embedding.sym2Map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α ↪ β) :
--|    Sym2 α ↪ Sym2 β
--|   `Sym2.map` as an embedding.
-- total

--| def Sym2.Mem.{u_1} {α : Type u_1} (x : α) (z : Sym2 α) : Prop
--|   This is a predicate that determines whether a given term is a member of a term of the
--|   symmetric square.  From this point of view, the symmetric square is the subtype of
--|   cardinality-two multisets on `α`.
-- total

--| instance Sym2.instSetLike.{u_1} {α : Type u_1} : SetLike (Sym2 α) α

--| instance Sym2.instPartialOrder.{u_1} {α : Type u_1} : PartialOrder (Sym2 α)

--| def Sym2.Mem.other.{u_1} {α : Type u_1} {a : α} {z : Sym2 α} (h : a ∈ z) : α
--|   Given an element of the unordered pair, give the other element using `Classical.choose`. See
--|   also `Mem.other'` for the computable version.
-- total

--| def Sym2.pmap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {P : α → Prop}
--|    (f : (a : α) → P a → β) (s : Sym2 α) : (∀ a ∈ s, P a) → Sym2 β
--|   Partial map. If `f : ∀ a, p a → β` is a partial function defined on `a : α` satisfying `p`,
--|   then `pmap f s h` is essentially the same as `map f s` but is defined only when all members of
--|   `s` satisfy `p`, using the proof to apply `f`.
-- total

--| def Sym2.attachWith.{u_1} {α : Type u_1} {P : α → Prop} (s : Sym2 α) (h : ∀ a ∈ s, P a) :
--|    Sym2 { a // P a }
--|   "Attach" a proof `P a` that holds for all the elements of `s` to produce a new Sym2 object
--|   with the same elements but in the type `{x // P x}`.
-- total

--| def Sym2.diag.{u_1} {α : Type u_1} (x : α) : Sym2 α
--|   A type `α` is naturally included in the diagonal of `α × α`, and this function gives the image
--|   of this diagonal in `Sym2 α`.
-- total

--| def Sym2.IsDiag.{u_1} {α : Type u_1} : Sym2 α → Prop
--|   A predicate for testing whether an element of `Sym2 α` is on the diagonal.
-- total

--| def Sym2.diagElem.{u_1} {α : Type u_1} (z : Sym2 α) : z.IsDiag → α
--|   Computably extract the element when known to be diagonal.
-- total

--| def Sym2.diagElemEquiv.{u_1} {α : Type u_1} : { a // a.IsDiag } ≃ α
--|   `Sym2.diagElem` and `Sym2.diag` as an equivalence.
-- total

--| def Sym2.diagSet.{u_1} {α : Type u_1} : Set (Sym2 α)
--|   The set of all `Sym2 α` elements on the diagonal.
-- total

--| def Sym2.fromRel.{u_1} {α : Type u_1} {r : α → α → Prop} (sym : Std.Symm r) : Set (Sym2 α)
--|   Symmetric relations define a set on `Sym2 α` by taking all those pairs of elements that are
--|   related.
-- total

--| def Sym2.fromRelNdrec.{u_1, u_4} {α : Type u_1} {r : α → α → Prop} {motive : Sort u_4}
--|    {sym : Std.Symm r} (z : Sym2 α) (hz : z ∈ Sym2.fromRel sym)
--|    (f : (a b : α) → r a b → motive) (h : ∀ (a b : α) (h : r a b), f a b h = f b a ⋯) :
--|    motive
--|   Non-dependent recursor on members of a `fromRel` set
-- total

--| def Equiv.sigmaFiberFromRel.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop}
--|    (sym : Std.Symm r) {f : α → β} (hf : r ≤ ⇑(Setoid.ker f)) :
--|    ↑(Sym2.fromRel sym) ≃ (b : β) × ↑(Sym2.fromRel ⋯)
--|   The `fromRel` set of a symmetric relation `r` is equivalent to summing that set restricted to
--|   fibers of a function `f`, given that `f` agrees on elements related by `r`.
-- total

--| def Equiv.sigmaQuotFromRel.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop}
--|    (sym : Std.Symm r) {r' : β → β → Prop} (f : r →r r') :
--|    ↑(Sym2.fromRel sym) ≃ (q : Quot r') × ↑(Sym2.fromRel ⋯)
--|   For a relation homomorphism `r →r r'` where `r` is symmetric, the `fromRel` set of `r` is
--|   equivalent to summing that set restricted to equivalence classes of `r'` using a `Subtype`,
--|   `Quot` version
-- total

--| def Equiv.sigmaQuotientFromRel.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop}
--|    (sym : Std.Symm r) {r' : Setoid β} (f : r →r ⇑r') :
--|    ↑(Sym2.fromRel sym) ≃ (q : Quotient r') × ↑(Sym2.fromRel ⋯)
--|   For a relation homomorphism `r →r r'` where `r` is symmetric, the `fromRel` set of `r` is
--|   equivalent to summing that set restricted to equivalence classes of `r'` using a `Subtype`,
--|   `Quotient` version
-- total

--| def Sym2.ToRel.{u_1} {α : Type u_1} (s : Set (Sym2 α)) (x y : α) : Prop
--|   The inverse to `Sym2.fromRel`. Given a set on `Sym2 α`, give a symmetric relation on `α` (see
--|   `Sym2.toRel_symm`).
-- total

--| def Sym2.toRelOrderEmbedding.{u_1} (α : Type u_1) : Set (Sym2 α) ↪o (α → α → Prop)
--|   `ToRel` induces an order embedding from `Sym2` sets to relations
-- total

--| def Sym2.fromRelOrderIso.{u_1} (α : Type u_1) : { r // Std.Symm r } ≃o Set (Sym2 α)
--|   `fromRel`/`ToRel` induce an order isomorphism between symmetric relations and `Sym2` sets
-- total

--| def Sym2.fromRelOrderEmbedding.{u_1} {α : Type u_1} : { r // Std.Symm r } ↪o Set (Sym2 α)
--|   `fromRel` induces an order embedding from symmetric relations to `Sym2` sets.
-- total

--| def Sym2.toMultiset.{u_4} {α : Type u_4} (z : Sym2 α) : Multiset α
--|   Map an unordered pair to an unordered list.
-- total

--| def Sym2.toFinset.{u_1} {α : Type u_1} [DecidableEq α] (z : Sym2 α) : Finset α
--|   Map an unordered pair to a finite set.
-- total

--| def Sym2.sym2EquivSym'.{u_1} {α : Type u_1} : Sym2 α ≃ Sym.Sym' α 2
--|   The symmetric square is equivalent to length-2 vectors up to permutations.
-- total

--| def Sym2.equivSym.{u_4} (α : Type u_4) : Sym2 α ≃ Sym α 2
--|   The symmetric square is equivalent to the second symmetric power.
-- total

--| def Sym2.equivMultiset.{u_4} (α : Type u_4) : Sym2 α ≃ { s // s.card = 2 }
--|   The symmetric square is equivalent to multisets of cardinality two. (This is currently a
--|   synonym for `equivSym`, but it's provided in case the definition for `Sym` changes.)
-- total

--| def Sym2.Mem.other'.{u_1} {α : Type u_1} [DecidableEq α] {a : α} {z : Sym2 α}
--|    (h : a ∈ z) : α
--|   Get the other element of the unordered pair using the decidable equality. This is the
--|   computable version of `Mem.other`.
-- total

--| instance Sym2.instUnique.{u_1} {α : Type u_1} [Unique α] : Unique (Sym2 α)

--| def Sym2.mul.{u_4} {M : Type u_4} [CommMagma M] : Sym2 M → M
--|   Multiplication as a function from `Sym2`.
-- total

--| def Sym2.add.{u_4} {M : Type u_4} [AddCommMagma M] : Sym2 M → M
--|   Addition as a function from `Sym2`.
-- total

--| def Set.sym2.{u_1} {α : Type u_1} (s : Set α) : Set (Sym2 α)
--|   For a set `s : Set α`, `s.sym2` is the set of all unordered pairs of elements from `s`.
-- total

/-! ## Tags of operations not declared in this module -/
