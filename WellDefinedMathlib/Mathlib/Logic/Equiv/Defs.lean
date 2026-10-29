module

public import Mathlib.Logic.Equiv.Defs
import all Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.IsEmpty.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Basic

/-!
# Well-definedness tags for `Mathlib.Logic.Equiv.Defs`

Mirror of `Mathlib.Logic.Equiv.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Logic.Equiv.Defs`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def EquivLike.toEquiv.{u, v, u_1} {α : Sort u} {β : Sort v} {F : Sort u_1}
--|    [EquivLike F α β] (f : F) : α ≃ β
--|   Turn an element of a type `F` satisfying `EquivLike F α β` into an actual `Equiv`. This is
--|   declared as the default coercion from `F` to `α ≃ β`.
-- total

--| instance instCoeTCEquivOfEquivLike.{u, v, u_1} {α : Sort u} {β : Sort v} {F : Sort u_1}
--|    [EquivLike F α β] : CoeTC F (α ≃ β)

--| abbrev Equiv.Perm.{u_1} (α : Sort u_1) : Sort (max 1 u_1)
--|   `Perm α` is the type of bijections from `α` to itself.
-- total

--| instance Equiv.instEquivLike.{u, v} {α : Sort u} {β : Sort v} : EquivLike (α ≃ β) α β

--| def Equiv.refl.{u_1} (α : Sort u_1) : α ≃ α
--|   Any type is equivalent to itself.
-- total

--| def Equiv.symm.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) : β ≃ α
--|   Inverse of an equivalence `e : α ≃ β`.
-- total

--| def Equiv.Simps.symm_apply.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) : β → α
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def Equiv.trans.{u, v, w} {α : Sort u} {β : Sort v} {γ : Sort w} (e₁ : α ≃ β)
--|    (e₂ : β ≃ γ) : α ≃ γ
--|   Composition of equivalences `e₁ : α ≃ β` and `e₂ : β ≃ γ`.
-- total

--| instance Equiv.instTrans.{u_1, u_2, u_3} : Trans Equiv Equiv Equiv

--| def Equiv.symmEquiv.{u_1, u_2} (α : Sort u_1) (β : Sort u_2) : α ≃ β ≃ (β ≃ α)
--|   `Equiv.symm` defines an equivalence between `α ≃ β` and `β ≃ α`.
-- total

--| instance Equiv.permUnique.{u} {α : Sort u} [Subsingleton α] : Unique (Equiv.Perm α)

--| abbrev Equiv.decidableEq.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) [DecidableEq β] :
--|    DecidableEq α
--|   Transfer `DecidableEq` across an equivalence.
-- total

--| abbrev Equiv.inhabited.{u, v} {α : Sort u} {β : Sort v} [Inhabited β] (e : α ≃ β) :
--|    Inhabited α
--|   If `α ≃ β` and `β` is inhabited, then so is `α`.
-- total

--| abbrev Equiv.unique.{u, v} {α : Sort u} {β : Sort v} [Unique β] (e : α ≃ β) : Unique α
--|   If `α ≃ β` and `β` is a singleton type, then so is `α`.
-- total

--| def Equiv.cast.{u_1} {α β : Sort u_1} (h : α = β) : α ≃ β
--|   Equivalence between equal types.
-- total

--| def Equiv.equivCongr.{u, v, w, u_1} {α : Sort u} {β : Sort v} {γ : Sort w} {δ : Sort u_1}
--|    (ab : α ≃ β) (cd : γ ≃ δ) : α ≃ γ ≃ (β ≃ δ)
--|   If `α` is equivalent to `β` and `γ` is equivalent to `δ`, then the type of equivalences `α ≃
--|   γ` is equivalent to the type of equivalences `β ≃ δ`.
-- total

--| def Equiv.permCongr.{u_1, u_2} {α' : Type u_1} {β' : Type u_2} (e : α' ≃ β') :
--|    Equiv.Perm α' ≃ Equiv.Perm β'
--|   If `α` is equivalent to `β`, then `Perm α` is equivalent to `Perm β`.
-- total

--| def Equiv.equivOfIsEmpty.{u_1, u_2} (α : Sort u_1) (β : Sort u_2) [IsEmpty α]
--|    [IsEmpty β] : α ≃ β
--|   Two empty types are equivalent.
-- total

--| def Equiv.equivEmpty.{u} (α : Sort u) [IsEmpty α] : α ≃ Empty
--|   If `α` is an empty type, then it is equivalent to the `Empty` type.
-- total

--| def Equiv.equivPEmpty.{u, v} (α : Sort v) [IsEmpty α] : α ≃ PEmpty.{u}
--|   If `α` is an empty type, then it is equivalent to the `PEmpty` type in any universe.
-- total

--| def Equiv.equivEmptyEquiv.{u} (α : Sort u) : α ≃ Empty ≃ IsEmpty α
--|   `α` is equivalent to an empty type iff `α` is empty.
-- total

--| def Equiv.propEquivPEmpty.{u_1} {p : Prop} (h : ¬p) : p ≃ PEmpty.{u_1}
--|   The `Sort` of proofs of a false proposition is equivalent to `PEmpty`.
-- total

--| def Equiv.ofUnique.{u, v} (α : Sort u) (β : Sort v) [Unique α] [Unique β] : α ≃ β
--|   If both `α` and `β` have a unique element, then `α ≃ β`.
-- total

--| def Equiv.equivPUnit.{u, v} (α : Sort u) [Unique α] : α ≃ PUnit.{v}
--|   If `α` has a unique element, then it is equivalent to any `PUnit`.
-- total

--| def Equiv.propEquivPUnit {p : Prop} (h : p) : p ≃ PUnit.{0}
--|   The `Sort` of proofs of a true proposition is equivalent to `PUnit`.
-- total

--| def Equiv.ulift.{u, v} {α : Type v} : ULift.{u, v} α ≃ α
--|   `ULift α` is equivalent to `α`.
-- total

--| def Equiv.plift.{u} {α : Sort u} : PLift α ≃ α
--|   `PLift α` is equivalent to `α`.
-- total

--| def Equiv.ofIff {P Q : Prop} (h : P ↔ Q) : P ≃ Q
--|   equivalence of propositions is the same as iff
-- total

--| def Equiv.arrowCongr.{u_1, u_2, u_3, u_4} {α₁ : Sort u_1} {β₁ : Sort u_2} {α₂ : Sort u_3}
--|    {β₂ : Sort u_4} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) : (α₁ → β₁) ≃ (α₂ → β₂)
--|   If `α₁` is equivalent to `α₂` and `β₁` is equivalent to `β₂`, then the type of maps `α₁ → β₁`
--|   is equivalent to the type of maps `α₂ → β₂`.
-- total

--| def Equiv.arrowCongr'.{u_1, u_2, u_3, u_4} {α₁ : Type u_1} {β₁ : Type u_2} {α₂ : Type u_3}
--|    {β₂ : Type u_4} (hα : α₁ ≃ α₂) (hβ : β₁ ≃ β₂) : (α₁ → β₁) ≃ (α₂ → β₂)
--|   A version of `Equiv.arrowCongr` in `Type`, rather than `Sort`.
--|
--|   The `equiv_rw` tactic is not able to use the default `Sort` level `Equiv.arrowCongr`, because
--|   Lean's universe rules will not unify `?l_1` with `imax (1 ?m_1)`.
-- total

--| def Equiv.conj.{u, v} {α : Sort u} {β : Sort v} (e : α ≃ β) : (α → α) ≃ (β → β)
--|   Conjugate a map `f : α → α` by an equivalence `α ≃ β`.
-- total

--| def Equiv.punitEquivPUnit.{v, w} : PUnit.{v} ≃ PUnit.{w}
--|   `PUnit` sorts in any two universes are equivalent.
-- total

--| def Equiv.propEquivBool : Prop ≃ Bool
--|   `Prop` is noncomputably equivalent to `Bool`.
-- total

--| def Equiv.arrowPUnitEquivPUnit.{v, w, u_1} (α : Sort u_1) : (α → PUnit.{v}) ≃ PUnit.{w}
--|   The sort of maps to `PUnit.{v}` is equivalent to `PUnit.{w}`.
-- total

--| def Equiv.piUnique.{u, u_1} {α : Sort u} [Unique α] (β : α → Sort u_1) :
--|    ((i : α) → β i) ≃ β default
--|   The equivalence `(∀ i, β i) ≃ β ⋆` when the domain of `β` only contains `⋆`
-- total

--| def Equiv.funUnique.{u, u_1} (α : Sort u) (β : Sort u_1) [Unique α] : (α → β) ≃ β
--|   If `α` has a unique term, then the type of function `α → β` is equivalent to `β`.
-- total

--| def Equiv.punitArrowEquiv.{u, u_1} (α : Sort u_1) : (PUnit.{u} → α) ≃ α
--|   The sort of maps from `PUnit` is equivalent to the codomain.
-- total

--| def Equiv.trueArrowEquiv.{u_1} (α : Sort u_1) : (True → α) ≃ α
--|   The sort of maps from `True` is equivalent to the codomain.
-- total

--| def Equiv.arrowPUnitOfIsEmpty.{u, u_1, u_2} (α : Sort u_1) (β : Sort u_2) [IsEmpty α] :
--|    (α → β) ≃ PUnit.{u}
--|   The sort of maps from a type that `IsEmpty` is equivalent to `PUnit`.
-- total

--| def Equiv.emptyArrowEquivPUnit.{u, u_1} (α : Sort u_1) : (Empty → α) ≃ PUnit.{u}
--|   The sort of maps from `Empty` is equivalent to `PUnit`.
-- total

--| def Equiv.pemptyArrowEquivPUnit.{u, u_1, u_2} (α : Sort u_1) :
--|    (PEmpty.{u_2} → α) ≃ PUnit.{u}
--|   The sort of maps from `PEmpty` is equivalent to `PUnit`.
-- total

--| def Equiv.falseArrowEquivPUnit.{u, u_1} (α : Sort u_1) : (False → α) ≃ PUnit.{u}
--|   The sort of maps from `False` is equivalent to `PUnit`.
-- total

--| def Equiv.psigmaEquivSigma.{u_1, u_2} {α : Type u_2} (β : α → Type u_1) :
--|    (i : α) ×' β i ≃ (i : α) × β i
--|   A `PSigma`-type is equivalent to the corresponding `Sigma`-type.
-- total

--| def Equiv.psigmaEquivSigmaPLift.{u_1, u_2} {α : Sort u_2} (β : α → Sort u_1) :
--|    (i : α) ×' β i ≃ (i : PLift α) × PLift (β i.down)
--|   A `PSigma`-type is equivalent to the corresponding `Sigma`-type.
-- total

--| def Equiv.psigmaCongrRight.{u, u_1, u_2} {α : Sort u} {β₁ : α → Sort u_1}
--|    {β₂ : α → Sort u_2} (F : (a : α) → β₁ a ≃ β₂ a) : (a : α) ×' β₁ a ≃ (a : α) ×' β₂ a
--|   A family of equivalences `Π a, β₁ a ≃ β₂ a` generates an equivalence between `Σ' a, β₁ a` and
--|   `Σ' a, β₂ a`.
-- total

--| def Equiv.sigmaCongrRight.{u_1, u_2, u_3} {α : Type u_3} {β₁ : α → Type u_1}
--|    {β₂ : α → Type u_2} (F : (a : α) → β₁ a ≃ β₂ a) : (a : α) × β₁ a ≃ (a : α) × β₂ a
--|   A family of equivalences `Π a, β₁ a ≃ β₂ a` generates an equivalence between `Σ a, β₁ a` and
--|   `Σ a, β₂ a`.
-- total

--| def Equiv.psigmaEquivSubtype.{v} {α : Type v} (P : α → Prop) : (i : α) ×' P i ≃ Subtype P
--|   A `PSigma` with `Prop` fibers is equivalent to the subtype.
-- total

--| def Equiv.sigmaPLiftEquivSubtype.{v} {α : Type v} (P : α → Prop) :
--|    (i : α) × PLift (P i) ≃ Subtype P
--|   A `Sigma` with `PLift` fibers is equivalent to the subtype.
-- total

--| def Equiv.sigmaULiftPLiftEquivSubtype.{v, u_1} {α : Type v} (P : α → Prop) :
--|    (i : α) × ULift.{u_1, 0} (PLift (P i)) ≃ Subtype P
--|   A `Sigma` with `fun i ↦ ULift (PLift (P i))` fibers is equivalent to `{ x // P x }`. Variant
--|   of `sigmaPLiftEquivSubtype`.
-- total

--| abbrev Equiv.Perm.sigmaCongrRight.{u_1, u_2} {α : Type u_1} {β : α → Type u_2}
--|    (F : (a : α) → Equiv.Perm (β a)) : Equiv.Perm ((a : α) × β a)
--|   A family of permutations `Π a, Perm (β a)` generates a permutation `Perm (Σ a, β₁ a)`.
-- total

--| def Equiv.functionSwap.{u_1, u_2, u_3} (α : Sort u_1) (β : Sort u_2)
--|    (γ : α → β → Sort u_3) : ((a : α) → (b : β) → γ a b) ≃ ((b : β) → (a : α) → γ a b)
--|   `Function.swap` as an equivalence.
-- total

--| def Equiv.sigmaCongrLeft.{u_1, u_2, u_3} {α₁ : Type u_1} {α₂ : Type u_2}
--|    {β : α₂ → Type u_3} (e : α₁ ≃ α₂) : (a : α₁) × β (e a) ≃ (a : α₂) × β a
--|   An equivalence `f : α₁ ≃ α₂` generates an equivalence between `Σ a, β (f a)` and `Σ a, β a`.
-- total

--| def Equiv.sigmaCongrLeft'.{u_1, u_2, u_3} {α₁ : Type u_1} {α₂ : Type u_2}
--|    {β : α₁ → Type u_3} (f : α₁ ≃ α₂) : (a : α₁) × β a ≃ (a : α₂) × β (f.symm a)
--|   Transporting a sigma type through an equivalence of the base
-- total

--| def Equiv.sigmaCongr.{u_1, u_2, u_3, u_4} {α₁ : Type u_1} {α₂ : Type u_2}
--|    {β₁ : α₁ → Type u_3} {β₂ : α₂ → Type u_4} (f : α₁ ≃ α₂)
--|    (F : (a : α₁) → β₁ a ≃ β₂ (f a)) : Sigma β₁ ≃ Sigma β₂
--|   Transporting a sigma type through an equivalence of the base and a family of equivalences of
--|   matching fibers
-- total

--| def Equiv.sigmaEquivProd.{u_1, u_2} (α : Type u_1) (β : Type u_2) : (_ : α) × β ≃ α × β
--|   `Sigma` type with a constant fiber is equivalent to the product.
-- total

--| def Equiv.sigmaEquivProdOfEquiv.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₁ : α → Type u_3} (F : (a : α) → β₁ a ≃ β) : Sigma β₁ ≃ α × β
--|   If each fiber of a `Sigma` type is equivalent to a fixed type, then the sigma type is
--|   equivalent to the product.
-- total

--| def Equiv.sigmaAssoc.{u_1, u_2, u_3} {α : Type u_1} {β : α → Type u_2}
--|    (γ : (a : α) → β a → Type u_3) :
--|    (ab : (a : α) × β a) × γ ab.fst ab.snd ≃ (a : α) × (b : β a) × γ a b
--|   The dependent product of types is associative up to an equivalence.
-- total

--| def Equiv.pSigmaAssoc.{u_1, u_2, u_3} {α : Sort u_1} {β : α → Sort u_2}
--|    (γ : (a : α) → β a → Sort u_3) :
--|    (ab : (a : α) ×' β a) ×' γ ab.fst ab.snd ≃ (a : α) ×' (b : β a) ×' γ a b
--|   The dependent product of sorts is associative up to an equivalence.
-- total

--| def Equiv.ofBijective.{u, v} {α : Sort u} {β : Sort v} (f : α → β)
--|    (hf : Function.Bijective f) : α ≃ β
--|   If `f` is a bijective function, then its domain is equivalent to its codomain.
-- total

--| def Equiv.bijectiveEquiv.{u, v} {α : Sort u} {β : Sort v} :
--|    { f // Function.Bijective f } ≃ (α ≃ β)
--|   Bijective functions are equivalent to equivalences.
-- total

--| def Quot.congr.{u, v} {α : Sort u} {β : Sort v} {ra : α → α → Prop} {rb : β → β → Prop}
--|    (e : α ≃ β) (eq : ∀ (a₁ a₂ : α), ra a₁ a₂ ↔ rb (e a₁) (e a₂)) : Quot ra ≃ Quot rb
--|   An equivalence `e : α ≃ β` generates an equivalence between quotient spaces, if `ra a₁ a₂ ↔ rb
--|   (e a₁) (e a₂)`.
-- total

--| def Quot.congrRight.{u} {α : Sort u} {r r' : α → α → Prop}
--|    (eq : ∀ (a₁ a₂ : α), r a₁ a₂ ↔ r' a₁ a₂) : Quot r ≃ Quot r'
--|   Quotients are congruent on equivalences under equality of their relation. An alternative is
--|   just to use rewriting with `eq`, but then computational proofs get stuck.
-- total

--| def Quot.congrLeft.{u, v} {α : Sort u} {β : Sort v} {r : α → α → Prop} (e : α ≃ β) :
--|    Quot r ≃ Quot fun b b' ↦ r (e.symm b) (e.symm b')
--|   An equivalence `e : α ≃ β` generates an equivalence between the quotient space of `α` by a
--|   relation `ra` and the quotient space of `β` by the image of this relation under `e`.
-- total

--| def Quotient.congr.{u, v} {α : Sort u} {β : Sort v} {ra : Setoid α} {rb : Setoid β}
--|    (e : α ≃ β) (eq : ∀ (a₁ a₂ : α), ra a₁ a₂ ↔ rb (e a₁) (e a₂)) :
--|    Quotient ra ≃ Quotient rb
--|   An equivalence `e : α ≃ β` generates an equivalence between quotient spaces, if `ra a₁ a₂ ↔ rb
--|   (e a₁) (e a₂)`.
-- total

--| def Quotient.congrRight.{u} {α : Sort u} {r r' : Setoid α}
--|    (eq : ∀ (a₁ a₂ : α), r a₁ a₂ ↔ r' a₁ a₂) : Quotient r ≃ Quotient r'
--|   Quotients are congruent on equivalences under equality of their relation. An alternative is
--|   just to use rewriting with `eq`, but then computational proofs get stuck.
-- total

--| def finZeroEquiv : Fin 0 ≃ Empty
--|   Equivalence between `Fin 0` and `Empty`.
-- total

--| def finZeroEquiv'.{u} : Fin 0 ≃ PEmpty.{u}
--|   Equivalence between `Fin 0` and `PEmpty`.
-- total

--| def finOneEquiv : Fin 1 ≃ Unit
--|   Equivalence between `Fin 1` and `Unit`.
-- total

--| def finTwoEquiv : Fin 2 ≃ Bool
--|   Equivalence between `Fin 2` and `Bool`.
-- total

--| def Equiv.sumIsLeft.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    { x // x.isLeft = true } ≃ α
--|   The left summand of `α ⊕ β` is equivalent to `α`.
-- total

--| def Equiv.sumIsRight.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    { x // x.isRight = true } ≃ β
--|   The right summand of `α ⊕ β` is equivalent to `β`.
-- total

--| abbrev Equiv.le.{u_1, u_2} {α : Type u_1} {β : Type u_2} (e : α ≃ β) [LE β] : LE α
--|   Transfer `LE` across an `Equiv`.
-- total

--| abbrev Equiv.lt.{u_1, u_2} {α : Type u_1} {β : Type u_2} (e : α ≃ β) [LT β] : LT α
--|   Transfer `LT` across an `Equiv`.
-- total

--| abbrev Equiv.max.{u_1, u_2} {α : Type u_1} {β : Type u_2} (e : α ≃ β) [Max β] : Max α
--|   Transfer `Max` across an `Equiv`.
-- total

--| abbrev Equiv.min.{u_1, u_2} {α : Type u_1} {β : Type u_2} (e : α ≃ β) [Min β] : Min α
--|   Transfer `Min` across an `Equiv`.
-- total

--| abbrev Equiv.ord.{u_1, u_2} {α : Type u_1} {β : Type u_2} (e : α ≃ β) [Ord β] : Ord α
--|   Transfer `Ord` across an `Equiv`.
-- total

/-! ## Tags of operations not declared in this module -/
