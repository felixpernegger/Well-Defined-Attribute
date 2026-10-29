module

public import Mathlib.Data.Set.Operations
import all Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Function.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Set.Operations`

Mirror of `Mathlib.Data.Set.Operations` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Set.Operations`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Set.instCompl.{u} {α : Type u} : Compl (Set α)

--| def Set.preimage.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set β) : Set α
--|   The preimage of `s : Set β` by `f : α → β`, written `f ⁻¹' s`, is the set of `x : α` such that
--|   `f x ∈ s`.

--| def Set.imageFactorization.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) :
--|    ↑s → ↑(f '' s)
--|   Restriction of `f` to `s` factors through `s.imageFactorization f : s → f '' s`.

--| def Set.kernImage.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) : Set β
--|   `kernImage f s` is the set of `y` such that `f ⁻¹ y ⊆ s`.

--| def Set.range.{u, u_1} {α : Type u} {ι : Sort u_1} (f : ι → α) : Set α
--|   Range of a function.
--|
--|   This function is more flexible than `f '' univ`, as the image requires that the domain is in
--|   Type and not an arbitrary Sort.

--| def Set.rangeFactorization.{u, u_1} {α : Type u} {ι : Sort u_1} (f : ι → α) :
--|    ι → ↑(Set.range f)
--|   Any map `f : ι → α` factors through a map `rangeFactorization f : ι → range f`.

--| def Set.rangeSplitting.{u, v} {α : Type u} {β : Type v} (f : α → β) : ↑(Set.range f) → α
--|   We can use the axiom of choice to pick a preimage for every element of `range f`.

--| def Set.prod.{u, v} {α : Type u} {β : Type v} (s : Set α) (t : Set β) : Set (α × β)
--|   The Cartesian product `Set.prod s t` is the set of `(a, b)` such that `a ∈ s` and `b ∈ t`.

--| instance Set.instSProd.{u, v} {α : Type u} {β : Type v} : SProd (Set α) (Set β) (Set (α × β))

--| def Set.diagonal.{u_1} (α : Type u_1) : Set (α × α)
--|   `diagonal α` is the set of `α × α` consisting of all pairs of the form `(a, a)`.

--| def Set.offDiag.{u} {α : Type u} (s : Set α) : Set (α × α)
--|   The off-diagonal of a set `s` is the set of pairs `(a, b)` with `a, b ∈ s` and `a ≠ b`.

--| def Set.pi.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} (s : Set ι)
--|    (t : (i : ι) → Set (α i)) : Set ((i : ι) → α i)
--|   Given an index set `ι` and a family of sets `t : Π i, Set (α i)`, `pi s t` is the set of
--|   dependent functions `f : Πa, π a` such that `f i` belongs to `t i` whenever `i ∈ s`.

--| def Set.EqOn.{u, v} {α : Type u} {β : Type v} (f₁ f₂ : α → β) (s : Set α) : Prop
--|   Two functions `f₁ f₂ : α → β` are equal on `s` if `f₁ x = f₂ x` for all `x ∈ s`.

--| def Set.MapsTo.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) (t : Set β) : Prop
--|   `MapsTo f s t` means that the image of `s` is contained in `t`.

--| def Set.MapsTo.restrict.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α)
--|    (t : Set β) (h : Set.MapsTo f s t) : ↑s → ↑t
--|   Given a map `f` sending `s : Set α` into `t : Set β`, restrict domain of `f` to `s` and the
--|   codomain to `t`. Same as `Subtype.map`.

--| def Set.restrictPreimage.{u, v} {α : Type u} {β : Type v} (t : Set β) (f : α → β) :
--|    ↑(f ⁻¹' t) → ↑t
--|   The restriction of a function onto the preimage of a set.

--| def Set.InjOn.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) : Prop
--|   `f` is injective on `s` if the restriction of `f` to `s` is injective.
-- `f` is only applied to the elements of `s`.
declare_well_defined {α β : Type*} (f : α → β) (s : Set α) :
  Set.InjOn f s if ∀ x ∈ s, DefinedAt (f x)

--| def Set.graphOn.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) : Set (α × β)
--|   The graph of a function `f : α → β` on a set `s`.

--| def Set.SurjOn.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) (t : Set β) : Prop
--|   `f` is surjective from `s` to `t` if `t` is contained in the image of `s`.

--| def Set.BijOn.{u, v} {α : Type u} {β : Type v} (f : α → β) (s : Set α) (t : Set β) : Prop
--|   `f` is bijective from `s` to `t` if `f` is injective on `s` and `f '' s = t`.

--| def Set.LeftInvOn.{u, v} {α : Type u} {β : Type v} (g : β → α) (f : α → β) (s : Set α) :
--|    Prop
--|   `g` is a left inverse to `f` on `s` means that `g (f x) = x` for all `x ∈ s`.

--| abbrev Set.RightInvOn.{u, v} {α : Type u} {β : Type v} (g : β → α) (f : α → β) (t : Set β) :
--|    Prop
--|   `g` is a right inverse to `f` on `t` if `f (g x) = x` for all `x ∈ t`.

--| def Set.InvOn.{u, v} {α : Type u} {β : Type v} (g : β → α) (f : α → β) (s : Set α)
--|    (t : Set β) : Prop
--|   `g` is an inverse to `f` viewed as a map from `s` to `t`

--| def Set.image2.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
--|    (s : Set α) (t : Set β) : Set γ
--|   The image of a binary function `f : α → β → γ` as a function `Set α → Set β → Set γ`.
--|   Mathematically this should be thought of as the image of the corresponding function `α × β →
--|   γ`.

--| def Set.seq.{u, v} {α : Type u} {β : Type v} (s : Set (α → β)) (t : Set α) : Set β
--|   Given a set `s` of functions `α → β` and `t : Set α`, `seq s t` is the union of `f '' t` over
--|   all `f ∈ s`.

/-! ## Tags of operations not declared in this module -/
