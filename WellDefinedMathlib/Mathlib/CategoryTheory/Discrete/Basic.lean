module

public import Mathlib.CategoryTheory.Discrete.Basic
import all Mathlib.CategoryTheory.Discrete.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.CategoryTheory.Functor.Basic
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Discrete.Basic`

Mirror of `Mathlib.CategoryTheory.Discrete.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.CategoryTheory.Discrete.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CategoryTheory.discreteEquiv.{u₁} {α : Type u₁} : CategoryTheory.Discrete α ≃ α
--|   `Discrete α` is equivalent to the original type `α`.
-- total

--| abbrev CategoryTheory.Discrete.Hom.mk'.{u₁} {α : Type u₁} {a b : α} (eq : b = a) :
--|    CategoryTheory.Discrete.Hom a b
--|   `Discrete.Hom.mk'` is the dual of `Discrete.Hom.mk`, which is needed for `to_dual`. Please
--|   avoid using this directly.
-- total

--| instance CategoryTheory.discreteCategory.{u₁} (α : Type u₁) :
--|    CategoryTheory.SmallCategory (CategoryTheory.Discrete α)

--| instance CategoryTheory.Discrete.instUnique.{u₁} {α : Type u₁} [Unique α] :
--|    Unique (CategoryTheory.Discrete α)

--| abbrev CategoryTheory.Discrete.eqToHom.{u₁} {α : Type u₁} {X Y : CategoryTheory.Discrete α}
--|    (h : X.as = Y.as) : X ⟶ Y
--|   Promote an equation between the wrapped terms in `X Y : Discrete α` to a morphism `X ⟶ Y` in
--|   the discrete category.
-- total

--| abbrev CategoryTheory.Discrete.eqToIso.{u₁} {α : Type u₁} {X Y : CategoryTheory.Discrete α}
--|    (h : X.as = Y.as) : X ≅ Y
--|   Promote an equation between the wrapped terms in `X Y : Discrete α` to an isomorphism `X ≅ Y`
--|   in the discrete category.
-- total

--| abbrev CategoryTheory.Discrete.eqToHom'.{u₁} {α : Type u₁} {a b : α} (h : a = b) :
--|    { as := a } ⟶ { as := b }
--|   A variant of `eqToHom` that lifts terms to the discrete category.
-- total

--| abbrev CategoryTheory.Discrete.eqToIso'.{u₁} {α : Type u₁} {a b : α} (h : a = b) :
--|    { as := a } ≅ { as := b }
--|   A variant of `eqToIso` that lifts terms to the discrete category.
-- total

--| def CategoryTheory.Discrete.functor.{v₂, u₁, u₂} {C : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} C] {I : Type u₁} (F : I → C) :
--|    CategoryTheory.Functor (CategoryTheory.Discrete I) C
--|   Any function `I → C` gives a functor `Discrete I ⥤ C`.
-- total

--| def CategoryTheory.Discrete.functorComp.{v₂, u₁, u₁', u₂} {C : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} C] {I : Type u₁} {J : Type u₁'} (f : J → C)
--|    (g : I → J) :
--|    CategoryTheory.Discrete.functor (f ∘ g) ≅
--|      (CategoryTheory.Discrete.functor (CategoryTheory.Discrete.mk ∘ g)).comp
--|        (CategoryTheory.Discrete.functor f)
--|   The discrete functor induced by a composition of maps can be written as a composition of two
--|   discrete functors.
-- total

--| def CategoryTheory.Discrete.natTrans.{v₂, u₁, u₂} {C : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} C] {I : Type u₁}
--|    {F G : CategoryTheory.Functor (CategoryTheory.Discrete I) C}
--|    (f : (i : CategoryTheory.Discrete I) → F.obj i ⟶ G.obj i) : F ⟶ G
--|   For functors out of a discrete category, a natural transformation is just a collection of
--|   maps, as the naturality squares are trivial.
-- total

--| def CategoryTheory.Discrete.natIso.{v₂, u₁, u₂} {C : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} C] {I : Type u₁}
--|    {F G : CategoryTheory.Functor (CategoryTheory.Discrete I) C}
--|    (f : (i : CategoryTheory.Discrete I) → F.obj i ≅ G.obj i) : F ≅ G
--|   For functors out of a discrete category, a natural isomorphism is just a collection of
--|   isomorphisms, as the naturality squares are trivial.
-- total

--| def CategoryTheory.Discrete.natIsoFunctor.{v₂, u₁, u₂} {C : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} C] {I : Type u₁}
--|    {F : CategoryTheory.Functor (CategoryTheory.Discrete I) C} :
--|    F ≅ CategoryTheory.Discrete.functor (F.obj ∘ CategoryTheory.Discrete.mk)
--|   Every functor `F` from a discrete category is naturally isomorphic (actually, equal) to
--|   `Discrete.functor (F.obj)`.
-- total

--| def CategoryTheory.Discrete.compNatIsoDiscrete.{v₂, v₃, u₁, u₂, u₃} {C : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} C] {I : Type u₁} {D : Type u₃}
--|    [CategoryTheory.Category.{v₃, u₃} D] (F : I → C) (G : CategoryTheory.Functor C D) :
--|    (CategoryTheory.Discrete.functor F).comp G ≅
--|      CategoryTheory.Discrete.functor (G.obj ∘ F)
--|   Composing `Discrete.functor F` with another functor `G` amounts to composing `F` with `G.obj`
-- total

--| def CategoryTheory.Discrete.equivalence.{u₁, u₂} {I : Type u₁} {J : Type u₂} (e : I ≃ J) :
--|    CategoryTheory.Discrete I ≌ CategoryTheory.Discrete J
--|   We can promote a type-level `Equiv` to an equivalence between the corresponding `discrete`
--|   categories.
-- total

--| def CategoryTheory.Discrete.equivOfEquivalence.{u₁, u₂} {α : Type u₁} {β : Type u₂}
--|    (h : CategoryTheory.Discrete α ≌ CategoryTheory.Discrete β) : α ≃ β
--|   We can convert an equivalence of `discrete` categories to a type-level `Equiv`.
-- total

--| def CategoryTheory.Discrete.opposite.{u₁} (α : Type u₁) :
--|    (CategoryTheory.Discrete α)ᵒᵖ ≌ CategoryTheory.Discrete α
--|   A discrete category is equivalent to its opposite category.
-- total

--| def CategoryTheory.piEquivalenceFunctorDiscrete.{v₁, u₁, u₂} (J : Type u₂) (C : Type u₁)
--|    [CategoryTheory.Category.{v₁, u₁} C] :
--|    J → C ≌ CategoryTheory.Functor (CategoryTheory.Discrete J) C
--|   The equivalence of categories `(J → C) ≌ (Discrete J ⥤ C)`.
-- total

--| def CategoryTheory.piEquivalenceFunctorDiscreteCompEvaluationIso.{v_1, u_1, u_2}
--|    (C : Type u_1) [CategoryTheory.Category.{v_1, u_1} C] {J : Type u_2} (j : J) :
--|    (CategoryTheory.piEquivalenceFunctorDiscrete J C).functor.comp
--|        ((CategoryTheory.evaluation (CategoryTheory.Discrete J) C).obj { as := j }) ≅
--|      CategoryTheory.Pi.eval (fun a ↦ C) j
--|   `piEquivalenceFunctorDiscrete` is compatible with `evaluation`.
-- total

/-! ## Tags of operations not declared in this module -/
