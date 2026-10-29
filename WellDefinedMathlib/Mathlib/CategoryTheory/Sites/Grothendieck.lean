module

public import Mathlib.CategoryTheory.Sites.Grothendieck
import all Mathlib.CategoryTheory.Sites.Grothendieck
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import WellDefinedMathlib.Mathlib.Data.Finset.Union
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Sites.Grothendieck`

Mirror of `Mathlib.CategoryTheory.Sites.Grothendieck` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.CategoryTheory.Sites.Grothendieck`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance CategoryTheory.GrothendieckTopology.instDFunLikeSetSieve.{v, u} (C : Type u)
--|    [CategoryTheory.Category.{v, u} C] :
--|    DFunLike (CategoryTheory.GrothendieckTopology C) C fun X ↦
--|      Set (CategoryTheory.Sieve X)

--| def CategoryTheory.GrothendieckTopology.copy.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (s : (X : C) → Set (CategoryTheory.Sieve X)) (h : J.sieves = s) :
--|    CategoryTheory.GrothendieckTopology C
--|   Given a `GrothendieckTopology` and a set of sieves `s` that is equal, form a new
--|   `GrothendieckTopology` whose set of sieves is definitionally equal to `s`.
-- total

--| def CategoryTheory.GrothendieckTopology.Covers.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C}
--|    (J : CategoryTheory.GrothendieckTopology C) (S : CategoryTheory.Sieve X)
--|    (f : Y ⟶ X) : Prop
--|   The sieve `S` on `X` `J`-covers an arrow `f` to `X` if `S.pullback f ∈ J Y`. This definition
--|   is an alternate way of presenting a Grothendieck topology.
-- total

--| def CategoryTheory.GrothendieckTopology.trivial.{v, u} (C : Type u)
--|    [CategoryTheory.Category.{v, u} C] : CategoryTheory.GrothendieckTopology C
--|   The trivial Grothendieck topology, in which only the maximal sieve is covering. This topology
--|   is also known as the indiscrete, coarse, or chaotic topology.
--|
--|   See [MM92] Chapter III, Section 2, example (a), or
--|   https://en.wikipedia.org/wiki/Grothendieck_topology#The_discrete_and_indiscrete_topologies
-- total

--| def CategoryTheory.GrothendieckTopology.discrete.{v, u} (C : Type u)
--|    [CategoryTheory.Category.{v, u} C] : CategoryTheory.GrothendieckTopology C
--|   The discrete Grothendieck topology, in which every sieve is covering.
--|
--|   See
--|   https://en.wikipedia.org/wiki/Grothendieck_topology#The_discrete_and_indiscrete_topologies.
-- total

--| instance CategoryTheory.GrothendieckTopology.instLEGrothendieckTopology.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] : LE (CategoryTheory.GrothendieckTopology C)

--| instance CategoryTheory.GrothendieckTopology.instPartialOrder.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] :
--|    PartialOrder (CategoryTheory.GrothendieckTopology C)

--| instance CategoryTheory.GrothendieckTopology.instInfSet.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] : InfSet (CategoryTheory.GrothendieckTopology C)

--| instance CategoryTheory.GrothendieckTopology.instCompleteLattice.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] :
--|    CompleteLattice (CategoryTheory.GrothendieckTopology C)

--| def CategoryTheory.GrothendieckTopology.dense.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] : CategoryTheory.GrothendieckTopology C
--|   The dense Grothendieck topology.
--|
--|   See https://ncatlab.org/nlab/show/dense+topology, or [MM92] Chapter III, Section 2, example
--|   (e).
-- total

--| def CategoryTheory.GrothendieckTopology.RightOreCondition.{v, u} (C : Type u)
--|    [CategoryTheory.Category.{v, u} C] : Prop
--|   A category satisfies the right Ore condition if any span can be completed to a commutative
--|   square. NB. Any category with pullbacks obviously satisfies the right Ore condition, see
--|   `right_ore_of_pullbacks`.
-- total

--| def CategoryTheory.GrothendieckTopology.atomic.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (hro : CategoryTheory.GrothendieckTopology.RightOreCondition C) :
--|    CategoryTheory.GrothendieckTopology C
--|   The atomic Grothendieck topology: a sieve is covering iff it is nonempty. For the pullback
--|   stability condition, we need the right Ore condition to hold.
--|
--|   See https://ncatlab.org/nlab/show/atomic+site, or [MM92] Chapter III, Section 2, example (f).
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (X : C) : Type (max u v)
--|   `J.Cover X` denotes the poset of covers of `X` with respect to the Grothendieck topology `J`.
-- total

--| instance CategoryTheory.GrothendieckTopology.instPreorderCover.{u_1, u_2} {C : Type u_1}
--|    [CategoryTheory.Category.{u_2, u_1} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (X : C) : Preorder (J.Cover X)

--| instance CategoryTheory.GrothendieckTopology.Cover.instCoeOutSieve.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} :
--|    CoeOut (J.Cover X) (CategoryTheory.Sieve X)

--| instance CategoryTheory.GrothendieckTopology.Cover.instCoeFunForallForallHomProp.{v, u}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} :
--|    CoeFun (J.Cover X) fun x ↦ ⦃Y : C⦄ → (Y ⟶ X) → Prop

--| instance CategoryTheory.GrothendieckTopology.Cover.instOrderTop.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} : OrderTop (J.Cover X)

--| instance CategoryTheory.GrothendieckTopology.Cover.instSemilatticeInf.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} : SemilatticeInf (J.Cover X)

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.precomp.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {S : J.Cover X} (I : S.Arrow) {Z : C}
--|    (g : Z ⟶ I.Y) : S.Arrow
--|   Given `I : S.Arrow` and a morphism `g : Z ⟶ I.Y`, this is the arrow in `S.Arrow` corresponding
--|   to `g ≫ I.f`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.precompRelation.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {S : J.Cover X} (I : S.Arrow) {Z : C}
--|    (g : Z ⟶ I.Y) : (I.precomp g).Relation I
--|   Given `I : S.Arrow` and a morphism `g : Z ⟶ I.Y`, this is the obvious relation from `I.precomp
--|   g` to `I`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.map.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {S T : J.Cover X} (I : S.Arrow)
--|    (f : S ⟶ T) : T.Arrow
--|   Map an `Arrow` along a refinement `S ⟶ T`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.Relation.map.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {S T : J.Cover X} {I₁ I₂ : S.Arrow}
--|    (r : I₁.Relation I₂) (f : S ⟶ T) : (I₁.map f).Relation (I₂.map f)
--|   Map an `Arrow.Relation` along a refinement `S ⟶ T`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.pullback.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C}
--|    {J : CategoryTheory.GrothendieckTopology C} (S : J.Cover X) (f : Y ⟶ X) : J.Cover Y
--|   Pull back a cover along a morphism.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.base.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {f : Y ⟶ X} {S : J.Cover X}
--|    (I : (S.pullback f).Arrow) : S.Arrow
--|   An arrow of `S.pullback f` gives rise to an arrow of `S`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.Relation.base.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {f : Y ⟶ X} {S : J.Cover X}
--|    {I₁ I₂ : (S.pullback f).Arrow} (r : I₁.Relation I₂) : I₁.base.Relation I₂.base
--|   A relation of `S.pullback f` gives rise to a relation of `S`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.pullbackId.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} (S : J.Cover X) :
--|    S.pullback (CategoryTheory.CategoryStruct.id X) ≅ S
--|   The isomorphism between `S` and the pullback of `S` w.r.t. the identity.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.pullbackComp.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X Y Z : C} (S : J.Cover X) (f : Z ⟶ Y) (g : Y ⟶ X) :
--|    S.pullback (CategoryTheory.CategoryStruct.comp f g) ≅ (S.pullback g).pullback f
--|   Pulling back with respect to a composition is the composition of the pullbacks.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.bind.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} (S : J.Cover X) (T : (I : S.Arrow) → J.Cover I.Y) : J.Cover X
--|   Combine a family of covers over a cover.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.bindToBase.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} (S : J.Cover X) (T : (I : S.Arrow) → J.Cover I.Y) : S.bind T ⟶ S
--|   The canonical morphism from `S.bind T` to `T`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.middle.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} {S : J.Cover X} {T : (I : S.Arrow) → J.Cover I.Y} (I : (S.bind T).Arrow) : C
--|   An arrow in bind has the form `A ⟶ B ⟶ X` where `A ⟶ B` is an arrow in `T I` for some `I`. and
--|   `B ⟶ X` is an arrow of `S`. This is the object `B`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.toMiddleHom.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} {S : J.Cover X} {T : (I : S.Arrow) → J.Cover I.Y} (I : (S.bind T).Arrow) :
--|    I.Y ⟶ I.middle
--|   An arrow in bind has the form `A ⟶ B ⟶ X` where `A ⟶ B` is an arrow in `T I` for some `I`. and
--|   `B ⟶ X` is an arrow of `S`. This is the hom `A ⟶ B`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.fromMiddleHom.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} {S : J.Cover X} {T : (I : S.Arrow) → J.Cover I.Y} (I : (S.bind T).Arrow) :
--|    I.middle ⟶ X
--|   An arrow in bind has the form `A ⟶ B ⟶ X` where `A ⟶ B` is an arrow in `T I` for some `I`. and
--|   `B ⟶ X` is an arrow of `S`. This is the hom `B ⟶ X`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.fromMiddle.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} {S : J.Cover X} {T : (I : S.Arrow) → J.Cover I.Y} (I : (S.bind T).Arrow) :
--|    S.Arrow
--|   An arrow in bind has the form `A ⟶ B ⟶ X` where `A ⟶ B` is an arrow in `T I` for some `I`. and
--|   `B ⟶ X` is an arrow of `S`. This is the hom `B ⟶ X`, as an arrow.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Arrow.toMiddle.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {X : C} {S : J.Cover X} {T : (I : S.Arrow) → J.Cover I.Y} (I : (S.bind T).Arrow) :
--|    (T I.fromMiddle).Arrow
--|   An arrow in bind has the form `A ⟶ B ⟶ X` where `A ⟶ B` is an arrow in `T I` for some `I`. and
--|   `B ⟶ X` is an arrow of `S`. This is the hom `A ⟶ B`, as an arrow.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.Relation.mk'.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {S : J.Cover X} {fst snd : S.Arrow}
--|    (r : fst.Relation snd) : S.Relation
--|   Constructor for `Cover.Relation` which takes as an input `r : I₁.Relation I₂` with `I₁ I₂ :
--|   S.Arrow`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.shape.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} (S : J.Cover X) :
--|    CategoryTheory.Limits.MulticospanShape
--|   The shape of the multiequalizer diagrams associated to `S : J.Cover X`.
-- total

--| def CategoryTheory.GrothendieckTopology.Cover.index.{v₁, u₁, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {D : Type u₁}
--|    [CategoryTheory.Category.{v₁, u₁} D] (S : J.Cover X)
--|    (P : CategoryTheory.Functor Cᵒᵖ D) :
--|    CategoryTheory.Limits.MulticospanIndex S.shape D
--|   To every `S : J.Cover X` and presheaf `P`, associate a `MulticospanIndex`.
-- total

--| abbrev CategoryTheory.GrothendieckTopology.Cover.multifork.{v₁, u₁, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {D : Type u₁}
--|    [CategoryTheory.Category.{v₁, u₁} D] (S : J.Cover X)
--|    (P : CategoryTheory.Functor Cᵒᵖ D) : CategoryTheory.Limits.Multifork (S.index P)
--|   The natural multifork associated to `S : J.Cover X` for a presheaf `P`. Saying that this
--|   multifork is a limit is essentially equivalent to the sheaf condition at the given object for
--|   the given covering sieve. See `Sheaf.lean` for an equivalent sheaf condition using this.
-- total

--| abbrev CategoryTheory.GrothendieckTopology.Cover.toMultiequalizer.{v₁, u₁, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C}
--|    {J : CategoryTheory.GrothendieckTopology C} {D : Type u₁}
--|    [CategoryTheory.Category.{v₁, u₁} D] (S : J.Cover X)
--|    (P : CategoryTheory.Functor Cᵒᵖ D)
--|    [CategoryTheory.Limits.HasMultiequalizer (S.index P)] :
--|    P.obj (Opposite.op X) ⟶ CategoryTheory.Limits.multiequalizer (S.index P)
--|   The canonical map from `P.obj (op X)` to the multiequalizer associated to a covering sieve,
--|   assuming such a multiequalizer exists. This will be used in `Sheaf.lean` to provide an
--|   equivalent sheaf condition in terms of multiequalizers.
-- total

--| def CategoryTheory.GrothendieckTopology.pullback.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C}
--|    (J : CategoryTheory.GrothendieckTopology C) (f : Y ⟶ X) :
--|    CategoryTheory.Functor (J.Cover X) (J.Cover Y)
--|   Pull back a cover along a morphism.
-- total

--| def CategoryTheory.GrothendieckTopology.pullbackId.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (X : C) :
--|    J.pullback (CategoryTheory.CategoryStruct.id X) ≅
--|      CategoryTheory.Functor.id (J.Cover X)
--|   Pulling back along the identity is naturally isomorphic to the identity functor.
-- total

--| def CategoryTheory.GrothendieckTopology.pullbackComp.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
--|    J.pullback (CategoryTheory.CategoryStruct.comp f g) ≅
--|      (J.pullback g).comp (J.pullback f)
--|   Pulling back along a composition is naturally isomorphic to the composition of the pullbacks.
-- total

/-! ## Tags of operations not declared in this module -/
