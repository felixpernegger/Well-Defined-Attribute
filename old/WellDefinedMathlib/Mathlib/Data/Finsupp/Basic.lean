import Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Max
import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedMathlib.Mathlib.Data.Finset.Prod
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Data.PNat.Notation

/-!
# Well-definedness tags for `Mathlib.Data.Finsupp.Basic`

Mirror of `Mathlib.Data.Finsupp.Basic` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Finsupp.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finsupp.graph.{u_1, u_5} {α : Type u_1} {M : Type u_5} [Zero M] (f : α →₀ M) :
--|    Finset (α × M)
--|   The graph of a finitely supported function over its support, i.e. the finset of input and
--|   output pairs with non-zero outputs.
-- total

--| def Finsupp.equivMapDomain.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [Zero M] (f : α ≃ β) (l : α →₀ M) : β →₀ M
--|   Given `f : α ≃ β`, we can map `l : α →₀ M` to `equivMapDomain f l : β →₀ M` (computably) by
--|   mapping the support forwards and the function backwards.
-- total

--| def Finsupp.equivCongrLeft.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [Zero M] (f : α ≃ β) : (α →₀ M) ≃ (β →₀ M)
--|   Given `f : α ≃ β`, the finitely supported function spaces are also in bijection: `(α →₀ M) ≃
--|   (β →₀ M)`.
--|
--|   This is the finitely-supported version of `Equiv.piCongrLeft`.
-- total

--| def Finsupp.mapDomain.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [AddCommMonoid M] (f : α → β) (x : α →₀ M) : β →₀ M
--|   Given `f : α → β` and `x : α →₀ M`, `mapDomain f x : β →₀ M` is the finitely supported
--|   function whose value at `b : β` is the sum of `v a` over all `a : α` such that `f a = b`.
-- total

--| def Finsupp.mapDomain.addMonoidHom.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    {M : Type u_5} [AddCommMonoid M] (f : α → β) : (α →₀ M) →+ β →₀ M
--|   `Finsupp.mapDomain` is an `AddMonoidHom`.
-- total

--| def Finsupp.mapDomainEmbedding.{u_12, u_13} {α : Type u_12} {β : Type u_13} (f : α ↪ β) :
--|    (α →₀ ℕ) ↪ β →₀ ℕ
--|   When `f` is an embedding we have an embedding `(α →₀ ℕ) ↪ (β →₀ ℕ)` given by `mapDomain`.
-- total

--| def Finsupp.comapDomain.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [Zero M] (f : α → β) (l : β →₀ M) (hf : Set.InjOn f (f ⁻¹' ↑l.support)) : α →₀ M
--|   Given `f : α → β`, `l : β →₀ M` and a proof `hf` that `f` is injective on the preimage of
--|   `l.support`, `comapDomain f l hf` is the finitely supported function from `α` to `M` given by
--|   composing `l` with `f`.
-- Injectivity is a proof argument; `0` off the range is the honest `l ∘ f`.
-- total

--| def Finsupp.comapDomain.addMonoidHom.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2}
--|    {M : Type u_5} [AddZeroClass M] {f : α → β} (hf : Function.Injective f) :
--|    (β →₀ M) →+ α →₀ M
--|   `Finsupp.comapDomain` is an `AddMonoidHom`.
-- total

--| def Finsupp.filter.{u_1, u_5} {α : Type u_1} {M : Type u_5} [Zero M] (p : α → Prop)
--|    [DecidablePred p] (f : α →₀ M) : α →₀ M
--|   `Finsupp.filter p f` is the finitely supported function that is `f a` if `p a` is true and `0`
--|   otherwise.
-- `0` off `p` is the documented, honest restriction.
-- total

--| def Finsupp.frange.{u_1, u_5} {α : Type u_1} {M : Type u_5} [Zero M] (f : α →₀ M) :
--|    Finset M
--|   `frange f` is the image of `f` on the support of `f`.
-- total

--| def Finsupp.subtypeDomain.{u_1, u_5} {α : Type u_1} {M : Type u_5} [Zero M] (p : α → Prop)
--|    (f : α →₀ M) : Subtype p →₀ M
--|   `subtypeDomain p f` is the restriction of the finitely supported function `f` to subtype `p`.
-- total

--| def Finsupp.subtypeDomainAddMonoidHom.{u_1, u_5} {α : Type u_1} {M : Type u_5}
--|    [AddZeroClass M] {p : α → Prop} : (α →₀ M) →+ Subtype p →₀ M
--|   `subtypeDomain` but as an `AddMonoidHom`.
-- total

--| def Finsupp.filterAddHom.{u_1, u_5} {α : Type u_1} {M : Type u_5} [AddZeroClass M]
--|    (p : α → Prop) [DecidablePred p] : (α →₀ M) →+ α →₀ M
--|   `Finsupp.filter` as an `AddMonoidHom`.
-- total

--| def Finsupp.uncurry.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5} [Zero M]
--|    (f : α →₀ β →₀ M) : α × β →₀ M
--|   Given a finitely supported function `f` from `α` to the type of finitely supported functions
--|   from `β` to `M`, `uncurry f` is the "uncurried" finitely supported function from `α × β` to
--|   `M`.
-- total

--| def Finsupp.curry.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5} [Zero M]
--|    (f : α × β →₀ M) : α →₀ β →₀ M
--|   Given a finitely supported function `f` from a product type `α × β` to `γ`, `curry f` is the
--|   "curried" finitely supported function from `α` to the type of finitely supported functions
--|   from `β` to `γ`.
-- total

--| def Finsupp.curryEquiv.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [Zero M] : (α × β →₀ M) ≃ (α →₀ β →₀ M)
--|   The equivalence between `α × β →₀ M` and `α →₀ β →₀ M` given by currying/uncurrying.
-- total

--| def Finsupp.curryAddEquiv.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [AddZeroClass M] : (α × β →₀ M) ≃+ (α →₀ β →₀ M)
--|   The additive monoid isomorphism between `α × β →₀ M` and `α →₀ β →₀ M` given by
--|   currying/uncurrying.
-- total

--| def Finsupp.sumElim.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} [Zero γ]
--|    (f : α →₀ γ) (g : β →₀ γ) : α ⊕ β →₀ γ
--|   `Finsupp.sumElim f g` maps `inl x` to `f x` and `inr y` to `g y`.
-- total

--| def Finsupp.sumFinsuppEquivProdFinsupp.{u_12, u_13, u_14} {α : Type u_12} {β : Type u_13}
--|    {γ : Type u_14} [Zero γ] : (α ⊕ β →₀ γ) ≃ (α →₀ γ) × (β →₀ γ)
--|   The equivalence between `(α ⊕ β) →₀ γ` and `(α →₀ γ) × (β →₀ γ)`.
--|
--|   This is the `Finsupp` version of `Equiv.sum_arrow_equiv_prod_arrow`.
-- total

--| def Finsupp.sumFinsuppAddEquivProdFinsupp.{u_5, u_12, u_13} {M : Type u_5} [AddMonoid M]
--|    {α : Type u_12} {β : Type u_13} : (α ⊕ β →₀ M) ≃+ (α →₀ M) × (β →₀ M)
--|   The additive equivalence between `(α ⊕ β) →₀ M` and `(α →₀ M) × (β →₀ M)`.
--|
--|   This is the `Finsupp` version of `Equiv.sum_arrow_equiv_prod_arrow`.
-- total

--| instance Finsupp.uniqueOfRight.{u_1, u_10} {α : Type u_1} {R : Type u_10} [Zero R]
--|    [Subsingleton R] : Unique (α →₀ R)

--| instance Finsupp.uniqueOfLeft.{u_1, u_10} {α : Type u_1} {R : Type u_10} [Zero R] [IsEmpty α] :
--|    Unique (α →₀ R)

--| def Finsupp.piecewise.{u_1, u_12} {α : Type u_1} {M : Type u_12} [Zero M] {P : α → Prop}
--|    [DecidablePred P] (f : Subtype P →₀ M) (g : { a // ¬P a } →₀ M) : α →₀ M
--|   Combine finitely supported functions over `{a // P a}` and `{a // ¬P a}`, by case-splitting on
--|   `P a`.
-- total

--| def Finsupp.extendDomain.{u_1, u_12} {α : Type u_1} {M : Type u_12} [Zero M]
--|    {P : α → Prop} [DecidablePred P] (f : Subtype P →₀ M) : α →₀ M
--|   Extend the domain of a `Finsupp` by using `0` where `P x` does not hold.
-- total

--| def Finsupp.restrictSupportEquiv.{u_1, u_12} {α : Type u_1} (s : Set α) (M : Type u_12)
--|    [AddCommMonoid M] : { f // ↑f.support ⊆ s } ≃ (↑s →₀ M)
--|   Given an `AddCommMonoid M` and `s : Set α`, `restrictSupportEquiv s M` is the `Equiv` between
--|   the subtype of finitely supported functions with support contained in `s` and the type of
--|   finitely supported functions from `s`.
-- total

--| def Finsupp.domCongr.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5}
--|    [AddCommMonoid M] (e : α ≃ β) : (α →₀ M) ≃+ (β →₀ M)
--|   Given `AddCommMonoid M` and `e : α ≃ β`, `domCongr e` is the corresponding `Equiv` between `α
--|   →₀ M` and `β →₀ M`.
--|
--|   This is `Finsupp.equivCongrLeft` as an `AddEquiv`.
-- total

--| def Finsupp.split.{u_4, u_5, u_12} {ι : Type u_4} {M : Type u_5} {αs : ι → Type u_12}
--|    [Zero M] (l : (i : ι) × αs i →₀ M) (i : ι) : αs i →₀ M
--|   Given `l`, a finitely supported function from the sigma type `Σ (i : ι), αs i` to `M` and an
--|   index element `i : ι`, `split l i` is the `i`th component of `l`, a finitely supported
--|   function from `as i` to `M`.
--|
--|   This is the `Finsupp` version of `Sigma.curry`.
-- total

--| def Finsupp.splitSupport.{u_4, u_5, u_12} {ι : Type u_4} {M : Type u_5}
--|    {αs : ι → Type u_12} [Zero M] (l : (i : ι) × αs i →₀ M) : Finset ι
--|   Given `l`, a finitely supported function from the sigma type `Σ (i : ι), αs i` to `β`,
--|   `split_support l` is the finset of indices in `ι` that appear in the support of `l`.
-- total

--| def Finsupp.splitComp.{u_4, u_5, u_6, u_12} {ι : Type u_4} {M : Type u_5} {N : Type u_6}
--|    {αs : ι → Type u_12} [Zero M] (l : (i : ι) × αs i →₀ M) [Zero N]
--|    (g : (i : ι) → (αs i →₀ M) → N)
--|    (hg : ∀ (i : ι) (x : αs i →₀ M), x = 0 ↔ g i x = 0) : ι →₀ N
--|   Given `l`, a finitely supported function from the sigma type `Σ i, αs i` to `β` and an
--|   `ι`-indexed family `g` of functions from `(αs i →₀ β)` to `γ`, `split_comp` defines a finitely
--|   supported function from the index type `ι` to `γ` given by composing `g i` with `split l i`.
-- total

--| def Finsupp.sigmaFinsuppEquivPiFinsupp.{u_1, u_13, u_14} {α : Type u_1} {η : Type u_13}
--|    [Fintype η] {ιs : η → Type u_14} [Zero α] :
--|    ((j : η) × ιs j →₀ α) ≃ ((j : η) → ιs j →₀ α)
--|   On a `Fintype η`, `Finsupp.split` is an equivalence between `(Σ (j : η), ιs j) →₀ α` and `Π j,
--|   (ιs j →₀ α)`.
--|
--|   This is the `Finsupp` version of `Equiv.Pi_curry`.
-- total

--| def Finsupp.sigmaFinsuppAddEquivPiFinsupp.{u_13, u_15, u_16} {η : Type u_13} [Fintype η]
--|    {α : Type u_15} {ιs : η → Type u_16} [AddMonoid α] :
--|    ((j : η) × ιs j →₀ α) ≃+ ((j : η) → ιs j →₀ α)
--|   On a `Fintype η`, `Finsupp.split` is an additive equivalence between `(Σ (j : η), ιs j) →₀ α`
--|   and `Π j, (ιs j →₀ α)`.
--|
--|   This is the `AddEquiv` version of `Finsupp.sigmaFinsuppEquivPiFinsupp`.
-- total

/-! ## Tags of operations not declared in this module -/
