module

public import Mathlib.Logic.Embedding.Basic
import all Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Logic.Embedding.Basic`

Mirror of `Mathlib.Logic.Embedding.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Logic.Embedding.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Function.instFunLikeEmbedding.{u, v} {α : Sort u} {β : Sort v} : FunLike (α ↪ β) α β

--| def Equiv.toEmbedding.{u, v} {α : Sort u} {β : Sort v} (f : α ≃ β) : α ↪ β
--|   Convert an `α ≃ β` to `α ↪ β`.
--|
--|   This is also available as a coercion `Equiv.coeEmbedding`. The explicit `Equiv.toEmbedding`
--|   version is preferred though, since the coercion can have issues inferring the type of the
--|   resulting embedding. For example:
--|
--|   ```lean
--|   …
-- total

--| instance Equiv.coeEmbedding.{u, v} {α : Sort u} {β : Sort v} : Coe (α ≃ β) (α ↪ β)

--| instance Function.Embedding.instUniqueOfIsEmpty.{u_1, u_2} {α : Sort u_1} {β : Sort u_2}
--|    [IsEmpty α] : Unique (α ↪ β)

--| def Function.Embedding.refl.{u_1} (α : Sort u_1) : α ↪ α
--|   The identity map as a `Function.Embedding`.
-- total

--| def Function.Embedding.trans.{u_1, u_2, u_3} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3}
--|    (f : α ↪ β) (g : β ↪ γ) : α ↪ γ
--|   Composition of `f : α ↪ β` and `g : β ↪ γ`.
-- total

--| instance Function.Embedding.instTrans.{u_1, u_2, u_3} :
--|    Trans Function.Embedding Function.Embedding Function.Embedding

--| def Function.Embedding.congr.{u, v, w, x} {α : Sort u} {β : Sort v} {γ : Sort w}
--|    {δ : Sort x} (e₁ : α ≃ β) (e₂ : γ ≃ δ) (f : α ↪ γ) : β ↪ δ
--|   Transfer an embedding along a pair of equivalences.
-- total

--| def Function.Embedding.ofSurjective.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (f : β → α)
--|    (hf : Function.Surjective f) : α ↪ β
--|   A right inverse `surjInv` of a surjective function as an `Embedding`.
-- Some right inverse `surjInv` of the surjective `f` (a choice, but always a right inverse).
-- total

--| def Function.Embedding.equivOfSurjective.{u_1, u_2} {α : Sort u_1} {β : Sort u_2}
--|    (f : α ↪ β) (hf : Function.Surjective ⇑f) : α ≃ β
--|   Convert a surjective `Embedding` to an `Equiv`
-- total

--| def Equiv.embeddingSurjectiveEquiv.{u_1, u_2} {α : Sort u_1} {β : Type u_2} :
--|    { f // Function.Surjective ⇑f } ≃ (α ≃ β)
--|   Surjective embeddings are equivalent to equivalences.
-- total

--| def Function.Embedding.ofIsEmpty.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} [IsEmpty α] :
--|    α ↪ β
--|   There is always an embedding from an empty type.
-- total

--| def Function.Embedding.setValue.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (f : α ↪ β)
--|    (a : α) (b : β) [(a' : α) → Decidable (a' = a)] [(a' : α) → Decidable (f a' = b)] :
--|    α ↪ β
--|   Change the value of an embedding `f` at one point. If the prescribed image is already occupied
--|   by some `f a'`, then swap the values at these two points.
-- total

--| def Function.Embedding.some.{u_1} {α : Type u_1} : α ↪ Option α
--|   Embedding into `Option α` using `some`.
-- total

--| def Function.Embedding.optionMap.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α ↪ β) :
--|    Option α ↪ Option β
--|   A version of `Option.map` for `Function.Embedding`s.
-- total

--| def Function.Embedding.subtype.{u_1} {α : Sort u_1} (p : α → Prop) : Subtype p ↪ α
--|   Embedding of a `Subtype`.
-- total

--| def Function.Embedding.quotientOut.{u_1} (α : Sort u_1) [s : Setoid α] : Quotient s ↪ α
--|   `Quotient.out` as an embedding.
-- total

--| def Function.Embedding.punit.{u_1, u_2} {β : Sort u_1} (b : β) : PUnit.{u_2} ↪ β
--|   Choosing an element `b : β` gives an embedding of `PUnit` into `β`.
-- total

--| def Function.Embedding.oneEmbeddingEquiv.{u_1, u_2} {one : Type u_1} {α : Type u_2}
--|    [Unique one] : (one ↪ α) ≃ α
--|   The equivalence `one ↪ α` with `α`, for `Unique one`.
-- total

--| def Function.Embedding.sectL.{u_1, u_2} (α : Type u_1) {β : Type u_2} (b : β) : α ↪ α × β
--|   Fixing an element `b : β` gives an embedding `α ↪ α × β`.
-- total

--| def Function.Embedding.sectR.{u_1, u_2} {α : Type u_1} (a : α) (β : Type u_2) : β ↪ α × β
--|   Fixing an element `a : α` gives an embedding `β ↪ α × β`.
-- total

--| def Function.Embedding.prodMap.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {δ : Type u_4} (e₁ : α ↪ β) (e₂ : γ ↪ δ) : α × γ ↪ β × δ
--|   If `e₁` and `e₂` are embeddings, then so is `Prod.map e₁ e₂ : (a, b) ↦ (e₁ a, e₂ b)`.
-- total

--| def Function.Embedding.pprodMap.{u_1, u_2, u_3, u_4} {α : Sort u_1} {β : Sort u_2}
--|    {γ : Sort u_3} {δ : Sort u_4} (e₁ : α ↪ β) (e₂ : γ ↪ δ) : α ×' γ ↪ β ×' δ
--|   If `e₁` and `e₂` are embeddings, then so is `fun ⟨a, b⟩ ↦ ⟨e₁ a, e₂ b⟩ : PProd α γ → PProd β
--|   δ`.
-- total

--| def Function.Embedding.sumMap.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2}
--|    {γ : Type u_3} {δ : Type u_4} (e₁ : α ↪ β) (e₂ : γ ↪ δ) : α ⊕ γ ↪ β ⊕ δ
--|   If `e₁` and `e₂` are embeddings, then so is `Sum.map e₁ e₂`.
-- total

--| def Function.Embedding.inl.{u_1, u_2} {α : Type u_1} {β : Type u_2} : α ↪ α ⊕ β
--|   The embedding of `α` into the sum `α ⊕ β`.
-- total

--| def Function.Embedding.inr.{u_1, u_2} {α : Type u_1} {β : Type u_2} : β ↪ α ⊕ β
--|   The embedding of `β` into the sum `α ⊕ β`.
-- total

--| def Function.Embedding.sigmaMk.{u_1, u_3} {α : Type u_1} {β : α → Type u_3} (a : α) :
--|    β a ↪ (x : α) × β x
--|   `Sigma.mk` as a `Function.Embedding`.
-- total

--| def Function.Embedding.sigmaMap.{u_1, u_2, u_3, u_4} {α : Type u_1} {α' : Type u_2}
--|    {β : α → Type u_3} {β' : α' → Type u_4} (f : α ↪ α')
--|    (g : (a : α) → β a ↪ β' (f a)) : (a : α) × β a ↪ (a' : α') × β' a'
--|   If `f : α ↪ α'` is an embedding and `g : Π a, β α ↪ β' (f α)` is a family of embeddings, then
--|   `Sigma.map f g` is an embedding.
-- total

--| def Function.Embedding.piCongrRight.{u_1, u_2, u_3} {α : Sort u_1} {β : α → Sort u_2}
--|    {γ : α → Sort u_3} (e : (a : α) → β a ↪ γ a) : ((a : α) → β a) ↪ (a : α) → γ a
--|   Define an embedding `(Π a : α, β a) ↪ (Π a : α, γ a)` from a family of embeddings `e : Π a, (β
--|   a ↪ γ a)`. This embedding sends `f` to `fun a ↦ e a (f a)`.
-- total

--| def Function.Embedding.arrowCongrRight.{u, v, w} {α : Sort u} {β : Sort v} {γ : Sort w}
--|    (e : α ↪ β) : (γ → α) ↪ γ → β
--|   An embedding `e : α ↪ β` defines an embedding `(γ → α) ↪ (γ → β)` that sends each `f` to `e ∘
--|   f`.
-- total

--| def Function.Embedding.arrowCongrLeft.{u, v, w} {α : Sort u} {β : Sort v} {γ : Sort w}
--|    [Inhabited γ] (e : α ↪ β) : (α → γ) ↪ β → γ
--|   An embedding `e : α ↪ β` defines an embedding `(α → γ) ↪ (β → γ)` for any inhabited type `γ`.
--|   This embedding sends each `f : α → γ` to a function `g : β → γ` such that `g ∘ e = f` and `g y
--|   = default` whenever `y ∉ range e`.
-- total

--| def Function.Embedding.subtypeMap.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} {p : α → Prop}
--|    {q : β → Prop} (f : α ↪ β) (h : ∀ ⦃x : α⦄, p x → q (f x)) :
--|    { x // p x } ↪ { y // q y }
--|   Restrict both domain and codomain of an embedding.
-- total

--| def Equiv.asEmbedding.{u_1, u_2} {β : Sort u_1} {α : Sort u_2} {p : β → Prop}
--|    (e : α ≃ Subtype p) : α ↪ β
--|   Given an equivalence to a subtype, produce an embedding to the elements of the corresponding
--|   set.
-- total

--| def Equiv.subtypeInjectiveEquivEmbedding.{u_1, u_2} (α : Sort u_1) (β : Sort u_2) :
--|    { f // Function.Injective f } ≃ (α ↪ β)
--|   The type of embeddings `α ↪ β` is equivalent to the subtype of all injective functions `α →
--|   β`.
-- total

--| def Equiv.embeddingCongr.{u_1, u_2, u_3, u_4} {α : Sort u_1} {β : Sort u_2} {γ : Sort u_3}
--|    {δ : Sort u_4} (h : α ≃ β) (h' : γ ≃ δ) : (α ↪ γ) ≃ (β ↪ δ)
--|   If `α₁ ≃ α₂` and `β₁ ≃ β₂`, then the type of embeddings `α₁ ↪ β₁` is equivalent to the type of
--|   embeddings `α₂ ↪ β₂`.
-- total

--| def subtypeOrLeftEmbedding.{u_1} {α : Type u_1} (p q : α → Prop) [DecidablePred p] :
--|    { x // p x ∨ q x } ↪ { x // p x } ⊕ { x // q x }
--|   A subtype `{x // p x ∨ q x}` over a disjunction of `p q : α → Prop` can be injectively split
--|   into a sum of subtypes `{x // p x} ⊕ {x // q x}` such that `¬ p x` is sent to the right.
-- total

--| def Subtype.impEmbedding.{u_1} {α : Type u_1} (p q : α → Prop)
--|    (h : ∀ (x : α), p x → q x) : { x // p x } ↪ { x // q x }
--|   A subtype `{x // p x}` can be injectively sent to into a subtype `{x // q x}`, if `p x → q x`
--|   for all `x : α`.
-- total

/-! ## Tags of operations not declared in this module -/
