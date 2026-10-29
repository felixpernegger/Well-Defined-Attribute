module

public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import all Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer`

Mirror of `Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CategoryTheory.Limits.MulticospanShape.prod.{w} (ι : Type w) :
--|    CategoryTheory.Limits.MulticospanShape
--|   Given a type `ι`, this is the shape of multiequalizer diagrams corresponding to situations
--|   where we want to equalize two families of maps `U i ⟶ V ⟨i, j⟩` and `U j ⟶ V ⟨i, j⟩` with `i :
--|   ι` and `j : ι`.
-- total

--| def CategoryTheory.Limits.MultispanShape.prod.{w} (ι : Type w) :
--|    CategoryTheory.Limits.MultispanShape
--|   Given a type `ι`, this is the shape of multicoequalizer diagrams corresponding to situations
--|   where we want to coequalize two families of maps `V ⟨i, j⟩ ⟶ U i` and `V ⟨i, j⟩ ⟶ U j` with `i
--|   : ι` and `j : ι`.
-- total

--| def CategoryTheory.Limits.MultispanShape.ofLinearOrder.{w} (ι : Type w) [LinearOrder ι] :
--|    CategoryTheory.Limits.MultispanShape
--|   Given a linearly ordered type `ι`, this is the shape of multicoequalizer diagrams
--|   corresponding to situations where we want to coequalize two families of maps `V ⟨i, j⟩ ⟶ U i`
--|   and `V ⟨i, j⟩ ⟶ U j` with `i < j`.
-- total

--| instance CategoryTheory.Limits.instUniqueLOfLinearOrderBool :
--|    Unique (CategoryTheory.Limits.MultispanShape.ofLinearOrder Bool).L

--| def CategoryTheory.Limits.WalkingMulticospan.Hom.comp.{w, w'}
--|    {J : CategoryTheory.Limits.MulticospanShape}
--|    {A B C : CategoryTheory.Limits.WalkingMulticospan J} : A.Hom B → B.Hom C → A.Hom C
--|   Composition of morphisms for `WalkingMulticospan`.
-- total

--| instance CategoryTheory.Limits.WalkingMulticospan.instSmallCategory.{w, w'}
--|    {J : CategoryTheory.Limits.MulticospanShape} :
--|    CategoryTheory.SmallCategory (CategoryTheory.Limits.WalkingMulticospan J)

--| def CategoryTheory.Limits.WalkingMulticospan.functorExt.{w, w', v_1, u_1}
--|    {J : CategoryTheory.Limits.MulticospanShape} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C]
--|    {F G : CategoryTheory.Functor (CategoryTheory.Limits.WalkingMulticospan J) C}
--|    (left :
--|      (i : J.L) →
--|        F.obj (CategoryTheory.Limits.WalkingMulticospan.left i) ≅
--|          G.obj (CategoryTheory.Limits.WalkingMulticospan.left i))
--|    (right :
--|      (i : J.R) →
--|        F.obj (CategoryTheory.Limits.WalkingMulticospan.right i) ≅
--|          G.obj (CategoryTheory.Limits.WalkingMulticospan.right i))
--|    (wl :
--|      ∀ (i : J.R),
--|        CategoryTheory.CategoryStruct.comp
--|            (F.map (CategoryTheory.Limits.WalkingMulticospan.Hom.fst i)) (right i).hom =
--|          CategoryTheory.CategoryStruct.comp (left (J.fst i)).hom
--|            (G.map (CategoryTheory.Limits.WalkingMulticospan.Hom.fst i)) := by
--|      cat_disch)
--|    (wr :
--|      ∀ (i : J.R),
--|        CategoryTheory.CategoryStruct.comp
--|            (F.map (CategoryTheory.Limits.WalkingMulticospan.Hom.snd i)) (right i).hom =
--|          CategoryTheory.CategoryStruct.comp (left (J.snd i)).hom
--|            (G.map (CategoryTheory.Limits.WalkingMulticospan.Hom.snd i)) := by
--|      cat_disch) :
--|    F ≅ G
--|   Construct a natural isomorphism between functors out of a walking multicospan from its
--|   components.
-- total

--| def CategoryTheory.Limits.WalkingMultispan.Hom.comp.{w, w'}
--|    {J : CategoryTheory.Limits.MultispanShape}
--|    {A B C : CategoryTheory.Limits.WalkingMultispan J} : A.Hom B → B.Hom C → A.Hom C
--|   Composition of morphisms for `WalkingMultispan`.
-- total

--| instance CategoryTheory.Limits.WalkingMultispan.instSmallCategory.{w, w'}
--|    {J : CategoryTheory.Limits.MultispanShape} :
--|    CategoryTheory.SmallCategory (CategoryTheory.Limits.WalkingMultispan J)

--| def CategoryTheory.Limits.WalkingMultispan.functorExt.{w, w', v_1, u_1}
--|    {J : CategoryTheory.Limits.MultispanShape} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C]
--|    {F G : CategoryTheory.Functor (CategoryTheory.Limits.WalkingMultispan J) C}
--|    (left :
--|      (i : J.L) →
--|        F.obj (CategoryTheory.Limits.WalkingMultispan.left i) ≅
--|          G.obj (CategoryTheory.Limits.WalkingMultispan.left i))
--|    (right :
--|      (i : J.R) →
--|        F.obj (CategoryTheory.Limits.WalkingMultispan.right i) ≅
--|          G.obj (CategoryTheory.Limits.WalkingMultispan.right i))
--|    (wl :
--|      ∀ (i : J.L),
--|        CategoryTheory.CategoryStruct.comp
--|            (F.map (CategoryTheory.Limits.WalkingMultispan.Hom.fst i))
--|            (right (J.fst i)).hom =
--|          CategoryTheory.CategoryStruct.comp (left i).hom
--|            (G.map (CategoryTheory.Limits.WalkingMultispan.Hom.fst i)) := by
--|      cat_disch)
--|    (wr :
--|      ∀ (i : J.L),
--|        CategoryTheory.CategoryStruct.comp
--|            (F.map (CategoryTheory.Limits.WalkingMultispan.Hom.snd i))
--|            (right (J.snd i)).hom =
--|          CategoryTheory.CategoryStruct.comp (left i).hom
--|            (G.map (CategoryTheory.Limits.WalkingMultispan.Hom.snd i)) := by
--|      cat_disch) :
--|    F ≅ G
--|   Construct a natural isomorphism between functors out of a walking multispan from its
--|   components.
-- total

--| instance CategoryTheory.Limits.WalkingMultispan.instUniqueHom.{w, w'}
--|    {J : CategoryTheory.Limits.MultispanShape}
--|    (a : CategoryTheory.Limits.WalkingMultispan J) : Unique (a ⟶ a)

--| def CategoryTheory.Limits.WalkingMultispan.equiv.{w, w'}
--|    (J : CategoryTheory.Limits.MultispanShape) :
--|    CategoryTheory.Limits.WalkingMultispan J ≃ J.L ⊕ J.R
--|   The bijection `WalkingMultispan J ≃ J.L ⊕ J.R`.
-- total

--| def CategoryTheory.Limits.WalkingMultispan.arrowEquiv.{w, w'}
--|    (J : CategoryTheory.Limits.MultispanShape) :
--|    CategoryTheory.Arrow (CategoryTheory.Limits.WalkingMultispan J) ≃
--|      CategoryTheory.Limits.WalkingMultispan J ⊕ J.L ⊕ J.L
--|   The bijection `Arrow (WalkingMultispan J) ≃ WalkingMultispan J ⊕ J.R ⊕ J.R`.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.multicospan.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C) :
--|    CategoryTheory.Functor (CategoryTheory.Limits.WalkingMulticospan J) C
--|   The multicospan associated to `I : MulticospanIndex`.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.fstPiMapOfIsLimit.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    (c : CategoryTheory.Limits.Fan I.left) {d : CategoryTheory.Limits.Fan I.right}
--|    (hd : CategoryTheory.Limits.IsLimit d) : c.pt ⟶ d.pt
--|   The induced map `∏ᶜ I.left ⟶ ∏ᶜ I.right` via `I.fst` for limiting fans.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.sndPiMapOfIsLimit.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    (c : CategoryTheory.Limits.Fan I.left) {d : CategoryTheory.Limits.Fan I.right}
--|    (hd : CategoryTheory.Limits.IsLimit d) : c.pt ⟶ d.pt
--|   The induced map `∏ᶜ I.left ⟶ ∏ᶜ I.right` via `I.snd` for limiting fans.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.parallelPairDiagramOfIsLimit.{w, w', v, u}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    (c : CategoryTheory.Limits.Fan I.left) {d : CategoryTheory.Limits.Fan I.right}
--|    (hd : CategoryTheory.Limits.IsLimit d) :
--|    CategoryTheory.Functor CategoryTheory.Limits.WalkingParallelPair C
--|   Taking the multiequalizer over the multicospan index is equivalent to taking the equalizer
--|   over the two morphisms `∏ᶜ I.left ⇉ ∏ᶜ I.right`. This is the diagram of the latter for
--|   limiting fans.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.fstPiMap.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasProduct I.left]
--|    [CategoryTheory.Limits.HasProduct I.right] : ∏ᶜ I.left ⟶ ∏ᶜ I.right
--|   The induced map `∏ᶜ I.left ⟶ ∏ᶜ I.right` via `I.fst`.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.sndPiMap.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasProduct I.left]
--|    [CategoryTheory.Limits.HasProduct I.right] : ∏ᶜ I.left ⟶ ∏ᶜ I.right
--|   The induced map `∏ᶜ I.left ⟶ ∏ᶜ I.right` via `I.snd`.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.parallelPairDiagram.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasProduct I.left]
--|    [CategoryTheory.Limits.HasProduct I.right] :
--|    CategoryTheory.Functor CategoryTheory.Limits.WalkingParallelPair C
--|   Taking the multiequalizer over the multicospan index is equivalent to taking the equalizer
--|   over the two morphisms `∏ᶜ I.left ⇉ ∏ᶜ I.right`. This is the diagram of the latter.
-- total

--| def CategoryTheory.Limits.MultispanIndex.multispan.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C) :
--|    CategoryTheory.Functor (CategoryTheory.Limits.WalkingMultispan J) C
--|   The multispan associated to `I : MultispanIndex`.
-- total

--| def CategoryTheory.Limits.MultispanIndex.fstSigmaMapOfIsColimit.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    {c : CategoryTheory.Limits.Cofan I.left} (d : CategoryTheory.Limits.Cofan I.right)
--|    (hc : CategoryTheory.Limits.IsColimit c) : c.pt ⟶ d.pt
--|   The induced map `∐ I.left ⟶ ∐ I.right` via `I.fst` for colimiting cofans.
-- total

--| def CategoryTheory.Limits.MultispanIndex.sndSigmaMapOfIsColimit.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    {c : CategoryTheory.Limits.Cofan I.left} (d : CategoryTheory.Limits.Cofan I.right)
--|    (hc : CategoryTheory.Limits.IsColimit c) : c.pt ⟶ d.pt
--|   The induced map `∐ I.left ⟶ ∐ I.right` via `I.snd` for colimiting cofans.
-- total

--| def CategoryTheory.Limits.MultispanIndex.parallelPairDiagramOfIsColimit.{w, w', v, u}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    {c : CategoryTheory.Limits.Cofan I.left} (d : CategoryTheory.Limits.Cofan I.right)
--|    (hc : CategoryTheory.Limits.IsColimit c) :
--|    CategoryTheory.Functor CategoryTheory.Limits.WalkingParallelPair C
--|   Taking the multicoequalizer over the multispan index is equivalent to taking the coequalizer
--|   over the two morphisms `∐ I.left ⇉ ∐ I.right`. This is the diagram of the latter for
--|   colimiting cofans.
-- total

--| def CategoryTheory.Limits.MultispanIndex.fstSigmaMap.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasCoproduct I.left]
--|    [CategoryTheory.Limits.HasCoproduct I.right] : ∐ I.left ⟶ ∐ I.right
--|   The induced map `∐ I.left ⟶ ∐ I.right` via `I.fst`.
-- total

--| def CategoryTheory.Limits.MultispanIndex.sndSigmaMap.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasCoproduct I.left]
--|    [CategoryTheory.Limits.HasCoproduct I.right] : ∐ I.left ⟶ ∐ I.right
--|   The induced map `∐ I.left ⟶ ∐ I.right` via `I.snd`.
-- total

--| abbrev CategoryTheory.Limits.MultispanIndex.parallelPairDiagram.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasCoproduct I.left]
--|    [CategoryTheory.Limits.HasCoproduct I.right] :
--|    CategoryTheory.Functor CategoryTheory.Limits.WalkingParallelPair C
--|   Taking the multicoequalizer over the multispan index is equivalent to taking the coequalizer
--|   over the two morphisms `∐ I.left ⇉ ∐ I.right`. This is the diagram of the latter.
-- total

--| abbrev CategoryTheory.Limits.Multifork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C) : Type (max (max (max w w') u) v)
--|   A multifork is a cone over a multicospan.
-- total

--| abbrev CategoryTheory.Limits.Multicofork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C) : Type (max (max (max w w') u) v)
--|   A multicofork is a cocone over a multispan.
-- total

--| def CategoryTheory.Limits.Multifork.ι.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    (K : CategoryTheory.Limits.Multifork I) (a : J.L) : K.pt ⟶ I.left a
--|   The maps from the cone point of a multifork to the objects on the left.
-- total

--| def CategoryTheory.Limits.Multifork.ofι.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C) (P : C)
--|    (ι : (a : J.L) → P ⟶ I.left a)
--|    (w :
--|      ∀ (b : J.R),
--|        CategoryTheory.CategoryStruct.comp (ι (J.fst b)) (I.fst b) =
--|          CategoryTheory.CategoryStruct.comp (ι (J.snd b)) (I.snd b)) :
--|    CategoryTheory.Limits.Multifork I
--|   Construct a multifork using a collection `ι` of morphisms.
-- total

--| def CategoryTheory.Limits.Multifork.ext.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    {t s : CategoryTheory.Limits.Multifork I} (e : t.pt ≅ s.pt)
--|    (h : ∀ (i : J.L), CategoryTheory.CategoryStruct.comp e.hom (s.ι i) = t.ι i := by
--|      cat_disch) :
--|    t ≅ s
--|   Constructor for isomorphisms between multiforks.
-- total

--| def CategoryTheory.Limits.Multifork.isoOfι.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    (t : CategoryTheory.Limits.Multifork I) :
--|    t ≅ CategoryTheory.Limits.Multifork.ofι I t.pt t.ι ⋯
--|   Every multifork is isomorphic to one of the form `Multifork.ofι`.
-- total

--| def CategoryTheory.Limits.Multifork.IsLimit.mk.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    (K : CategoryTheory.Limits.Multifork I)
--|    (lift : (E : CategoryTheory.Limits.Multifork I) → E.pt ⟶ K.pt)
--|    (fac :
--|      ∀ (E : CategoryTheory.Limits.Multifork I) (i : J.L),
--|        CategoryTheory.CategoryStruct.comp (lift E) (K.ι i) = E.ι i)
--|    (uniq :
--|      ∀ (E : CategoryTheory.Limits.Multifork I) (m : E.pt ⟶ K.pt),
--|        (∀ (i : J.L), CategoryTheory.CategoryStruct.comp m (K.ι i) = E.ι i) →
--|          m = lift E) :
--|    CategoryTheory.Limits.IsLimit K
--|   This definition provides a convenient way to show that a multifork is a limit.
-- total

--| def CategoryTheory.Limits.Multifork.IsLimit.lift.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    {K : CategoryTheory.Limits.Multifork I} (hK : CategoryTheory.Limits.IsLimit K)
--|    {T : C} (k : (a : J.L) → T ⟶ I.left a)
--|    (hk :
--|      ∀ (b : J.R),
--|        CategoryTheory.CategoryStruct.comp (k (J.fst b)) (I.fst b) =
--|          CategoryTheory.CategoryStruct.comp (k (J.snd b)) (I.snd b)) :
--|    T ⟶ K.pt
--|   Constructor for morphisms to the point of a limit multifork.
-- total

--| def CategoryTheory.Limits.Multifork.isLimitEquivOfIsos.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I I' : CategoryTheory.Limits.MulticospanIndex J C}
--|    (c : CategoryTheory.Limits.Multifork I) (c' : CategoryTheory.Limits.Multifork I')
--|    (e : c.pt ≅ c'.pt) (el : (i : J.L) → I.left i ≅ I'.left i)
--|    (er : (i : J.R) → I.right i ≅ I'.right i)
--|    (hl :
--|      ∀ (i : J.R),
--|        CategoryTheory.CategoryStruct.comp (I.fst i) (er i).hom =
--|          CategoryTheory.CategoryStruct.comp (el (J.fst i)).hom (I'.fst i) := by
--|      cat_disch)
--|    (hr :
--|      ∀ (i : J.R),
--|        CategoryTheory.CategoryStruct.comp (I.snd i) (er i).hom =
--|          CategoryTheory.CategoryStruct.comp (el (J.snd i)).hom (I'.snd i) := by
--|      cat_disch)
--|    (he :
--|      ∀ (i : J.L),
--|        CategoryTheory.CategoryStruct.comp e.hom (c'.ι i) =
--|          CategoryTheory.CategoryStruct.comp (c.ι i) (el i).hom := by
--|      cat_disch) :
--|    CategoryTheory.Limits.IsLimit c ≃ CategoryTheory.Limits.IsLimit c'
--|   Given two multiforks with isomorphic components in such a way that the natural diagrams
--|   commute, then one is a limit if and only if the other one is.
-- total

--| def CategoryTheory.Limits.Multifork.toPiFork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    {c : CategoryTheory.Limits.Fan I.left} (hc : CategoryTheory.Limits.IsLimit c)
--|    {d : CategoryTheory.Limits.Fan I.right} (hd : CategoryTheory.Limits.IsLimit d)
--|    (K : CategoryTheory.Limits.Multifork I) :
--|    CategoryTheory.Limits.Fork (I.fstPiMapOfIsLimit c hd) (I.sndPiMapOfIsLimit c hd)
--|   Given a multifork, we may obtain a fork over `∏ᶜ I.left ⇉ ∏ᶜ I.right`.
-- total

--| def CategoryTheory.Limits.Multifork.ofPiFork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    {I : CategoryTheory.Limits.MulticospanIndex J C}
--|    {c : CategoryTheory.Limits.Fan I.left} {d : CategoryTheory.Limits.Fan I.right}
--|    {hd : CategoryTheory.Limits.IsLimit d}
--|    (a :
--|      CategoryTheory.Limits.Fork (I.fstPiMapOfIsLimit c hd)
--|        (I.sndPiMapOfIsLimit c hd)) :
--|    CategoryTheory.Limits.Multifork I
--|   Given a fork over `∏ᶜ I.left ⇉ ∏ᶜ I.right`, we may obtain a multifork.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.toPiForkFunctor.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    {c : CategoryTheory.Limits.Fan I.left} (hc : CategoryTheory.Limits.IsLimit c)
--|    {d : CategoryTheory.Limits.Fan I.right} (hd : CategoryTheory.Limits.IsLimit d) :
--|    CategoryTheory.Functor (CategoryTheory.Limits.Multifork I)
--|      (CategoryTheory.Limits.Fork (I.fstPiMapOfIsLimit c hd) (I.sndPiMapOfIsLimit c hd))
--|   `Multifork.toPiFork` as a functor.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.ofPiForkFunctor.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    {c : CategoryTheory.Limits.Fan I.left} {d : CategoryTheory.Limits.Fan I.right}
--|    (hd : CategoryTheory.Limits.IsLimit d) :
--|    CategoryTheory.Functor
--|      (CategoryTheory.Limits.Fork (I.fstPiMapOfIsLimit c hd) (I.sndPiMapOfIsLimit c hd))
--|      (CategoryTheory.Limits.Multifork I)
--|   `Multifork.ofPiFork` as a functor.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.multiforkEquivPiForkOfIsLimit.{w, w', v, u}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    {c : CategoryTheory.Limits.Fan I.left} (hc : CategoryTheory.Limits.IsLimit c)
--|    {d : CategoryTheory.Limits.Fan I.right} (hd : CategoryTheory.Limits.IsLimit d) :
--|    CategoryTheory.Limits.Multifork I ≌
--|      CategoryTheory.Limits.Fork (I.fstPiMapOfIsLimit c hd) (I.sndPiMapOfIsLimit c hd)
--|   The category of multiforks is equivalent to the category of forks over `∏ᶜ I.left ⇉ ∏ᶜ
--|   I.right`. It then follows from `CategoryTheory.IsLimit.ofPreservesConeTerminal` (or
--|   `reflects`) that it preserves and reflects limit cones.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.multiforkEquivPiFork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasProduct I.left]
--|    [CategoryTheory.Limits.HasProduct I.right] :
--|    CategoryTheory.Limits.Multifork I ≌ CategoryTheory.Limits.Fork I.fstPiMap I.sndPiMap
--|   The category of multiforks is equivalent to the category of forks over `∏ᶜ I.left ⇉ ∏ᶜ
--|   I.right`. It then follows from `CategoryTheory.IsLimit.ofPreservesConeTerminal` (or
--|   `reflects`) that it preserves and reflects limit cones.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.ofParallelHoms.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.Limits.MulticospanShape)
--|    {X Y : C} (f g : X ⟶ Y) : CategoryTheory.Limits.MulticospanIndex J C
--|   The constant `MulticospanShape` for a pair of parallel morphisms.
-- total

--| def CategoryTheory.Limits.MulticospanIndex.multiforkOfParallelHomsEquivFork.{v, u, u_1,
--|      u_2}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    (J : CategoryTheory.Limits.MulticospanShape) [Unique J.L] [Unique J.R] {X Y : C}
--|    (f g : X ⟶ Y) :
--|    CategoryTheory.Limits.Multifork
--|        (CategoryTheory.Limits.MulticospanIndex.ofParallelHoms J f g) ≌
--|      CategoryTheory.Limits.Fork f g
--|   A fork on a pair of morphisms `f` and `g` is the same as a multifork on the single point index
--|   defined by `f` and `g`.
-- total

--| def CategoryTheory.Limits.Multicofork.π.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    (K : CategoryTheory.Limits.Multicofork I) (b : J.R) : I.right b ⟶ K.pt
--|   The maps to the cocone point of a multicofork from the objects on the right.
-- total

--| def CategoryTheory.Limits.Multicofork.ofπ.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C) (P : C)
--|    (π : (b : J.R) → I.right b ⟶ P)
--|    (w :
--|      ∀ (a : J.L),
--|        CategoryTheory.CategoryStruct.comp (I.fst a) (π (J.fst a)) =
--|          CategoryTheory.CategoryStruct.comp (I.snd a) (π (J.snd a))) :
--|    CategoryTheory.Limits.Multicofork I
--|   Construct a multicofork using a collection `π` of morphisms.
-- total

--| def CategoryTheory.Limits.Multicofork.IsColimit.mk.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    (K : CategoryTheory.Limits.Multicofork I)
--|    (desc : (E : CategoryTheory.Limits.Multicofork I) → K.pt ⟶ E.pt)
--|    (fac :
--|      ∀ (E : CategoryTheory.Limits.Multicofork I) (i : J.R),
--|        CategoryTheory.CategoryStruct.comp (K.π i) (desc E) = E.π i)
--|    (uniq :
--|      ∀ (E : CategoryTheory.Limits.Multicofork I) (m : K.pt ⟶ E.pt),
--|        (∀ (i : J.R), CategoryTheory.CategoryStruct.comp (K.π i) m = E.π i) →
--|          m = desc E) :
--|    CategoryTheory.Limits.IsColimit K
--|   This definition provides a convenient way to show that a multicofork is a colimit.
-- total

--| def CategoryTheory.Limits.Multicofork.IsColimit.desc.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    {K : CategoryTheory.Limits.Multicofork I} (hK : CategoryTheory.Limits.IsColimit K)
--|    {T : C} (k : (a : J.R) → I.right a ⟶ T)
--|    (hk :
--|      ∀ (b : J.L),
--|        CategoryTheory.CategoryStruct.comp (I.fst b) (k (J.fst b)) =
--|          CategoryTheory.CategoryStruct.comp (I.snd b) (k (J.snd b))) :
--|    K.pt ⟶ T
--|   Constructor for morphisms from the point of a colimit multicofork.
-- total

--| def CategoryTheory.Limits.Multicofork.toSigmaCofork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    {c : CategoryTheory.Limits.Cofan I.left} (hc : CategoryTheory.Limits.IsColimit c)
--|    {d : CategoryTheory.Limits.Cofan I.right} (hd : CategoryTheory.Limits.IsColimit d)
--|    (K : CategoryTheory.Limits.Multicofork I) :
--|    CategoryTheory.Limits.Cofork (I.fstSigmaMapOfIsColimit d hc)
--|      (I.sndSigmaMapOfIsColimit d hc)
--|   Given a multicofork, we may obtain a cofork over `∐ I.left ⇉ ∐ I.right`.
-- total

--| def CategoryTheory.Limits.Multicofork.ofSigmaCofork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    {c : CategoryTheory.Limits.Cofan I.left} {hc : CategoryTheory.Limits.IsColimit c}
--|    {d : CategoryTheory.Limits.Cofan I.right}
--|    (a :
--|      CategoryTheory.Limits.Cofork (I.fstSigmaMapOfIsColimit d hc)
--|        (I.sndSigmaMapOfIsColimit d hc)) :
--|    CategoryTheory.Limits.Multicofork I
--|   Given a cofork over `∐ I.left ⇉ ∐ I.right`, we may obtain a multicofork.
-- total

--| def CategoryTheory.Limits.Multicofork.ext.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    {K K' : CategoryTheory.Limits.Multicofork I} (e : K.pt ≅ K'.pt)
--|    (h : ∀ (i : J.R), CategoryTheory.CategoryStruct.comp (K.π i) e.hom = K'.π i := by
--|      cat_disch) :
--|    K ≅ K'
--|   Constructor for isomorphisms between multicoforks.
-- total

--| def CategoryTheory.Limits.Multicofork.isoOfπ.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    {I : CategoryTheory.Limits.MultispanIndex J C}
--|    (t : CategoryTheory.Limits.Multicofork I) :
--|    t ≅ CategoryTheory.Limits.Multicofork.ofπ I t.pt t.π ⋯
--|   Every multicofork is isomorphic to one of the form `Multicofork.ofπ`.
-- total

--| def CategoryTheory.Limits.MultispanIndex.toSigmaCoforkFunctor.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    {c : CategoryTheory.Limits.Cofan I.left} (hc : CategoryTheory.Limits.IsColimit c)
--|    {d : CategoryTheory.Limits.Cofan I.right} (hd : CategoryTheory.Limits.IsColimit d) :
--|    CategoryTheory.Functor (CategoryTheory.Limits.Multicofork I)
--|      (CategoryTheory.Limits.Cofork (I.fstSigmaMapOfIsColimit d hc)
--|        (I.sndSigmaMapOfIsColimit d hc))
--|   `Multicofork.toSigmaCofork` as a functor.
-- total

--| def CategoryTheory.Limits.MultispanIndex.ofSigmaCoforkFunctor.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    {c : CategoryTheory.Limits.Cofan I.left} (hc : CategoryTheory.Limits.IsColimit c)
--|    {d : CategoryTheory.Limits.Cofan I.right} :
--|    CategoryTheory.Functor
--|      (CategoryTheory.Limits.Cofork (I.fstSigmaMapOfIsColimit d hc)
--|        (I.sndSigmaMapOfIsColimit d hc))
--|      (CategoryTheory.Limits.Multicofork I)
--|   `Multicofork.ofSigmaCofork` as a functor.
-- total

--| def CategoryTheory.Limits.MultispanIndex.multicoforkEquivSigmaCoforkOfIsColimit.{w, w', v,
--|      u}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    {c : CategoryTheory.Limits.Cofan I.left} (hc : CategoryTheory.Limits.IsColimit c)
--|    {d : CategoryTheory.Limits.Cofan I.right} (hd : CategoryTheory.Limits.IsColimit d) :
--|    CategoryTheory.Limits.Multicofork I ≌
--|      CategoryTheory.Limits.Cofork (I.fstSigmaMapOfIsColimit d hc)
--|        (I.sndSigmaMapOfIsColimit d hc)
--|   The category of multicoforks is equivalent to the category of coforks over `∐ I.left ⇉ ∐
--|   I.right`. It then follows from `CategoryTheory.IsColimit.ofPreservesCoconeInitial` (or
--|   `reflects`) that it preserves and reflects colimit cocones.
-- total

--| def CategoryTheory.Limits.MultispanIndex.multicoforkEquivSigmaCofork.{w, w', v, u}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasCoproduct I.left]
--|    [CategoryTheory.Limits.HasCoproduct I.right] :
--|    CategoryTheory.Limits.Multicofork I ≌
--|      CategoryTheory.Limits.Cofork I.fstSigmaMap I.sndSigmaMap
--|   The category of multicoforks is equivalent to the category of coforks over `∐ I.left ⇉ ∐
--|   I.right`. It then follows from `CategoryTheory.IsColimit.ofPreservesCoconeInitial` (or
--|   `reflects`) that it preserves and reflects colimit cocones.
-- total

--| abbrev CategoryTheory.Limits.HasMultiequalizer.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C) : Prop
--|   For `I : MulticospanIndex J C`, we say that it has a multiequalizer if the associated
--|   multicospan has a limit.
-- total

--| abbrev CategoryTheory.Limits.multiequalizer.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasMultiequalizer I] : C
--|   The multiequalizer of `I : MulticospanIndex J C`.
-- total

--| abbrev CategoryTheory.Limits.HasMulticoequalizer.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C) : Prop
--|   For `I : MultispanIndex J C`, we say that it has a multicoequalizer if the associated
--|   multicospan has a limit.
-- total

--| abbrev CategoryTheory.Limits.multicoequalizer.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasMulticoequalizer I] : C
--|   The multicoequalizer of `I : MultispanIndex J C`.
-- total

--| abbrev CategoryTheory.Limits.Multiequalizer.ι.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasMultiequalizer I] (a : J.L) :
--|    CategoryTheory.Limits.multiequalizer I ⟶ I.left a
--|   The canonical map from the multiequalizer to the objects on the left.
-- total

--| abbrev CategoryTheory.Limits.Multiequalizer.multifork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasMultiequalizer I] : CategoryTheory.Limits.Multifork I
--|   The multifork associated to the multiequalizer.
-- total

--| abbrev CategoryTheory.Limits.Multiequalizer.lift.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasMultiequalizer I] (W : C) (k : (a : J.L) → W ⟶ I.left a)
--|    (h :
--|      ∀ (b : J.R),
--|        CategoryTheory.CategoryStruct.comp (k (J.fst b)) (I.fst b) =
--|          CategoryTheory.CategoryStruct.comp (k (J.snd b)) (I.snd b)) :
--|    W ⟶ CategoryTheory.Limits.multiequalizer I
--|   Construct a morphism to the multiequalizer from its universal property.
-- total

--| def CategoryTheory.Limits.Multiequalizer.isoEqualizer.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasMultiequalizer I]
--|    [CategoryTheory.Limits.HasProduct I.left]
--|    [CategoryTheory.Limits.HasProduct I.right] :
--|    CategoryTheory.Limits.multiequalizer I ≅
--|      CategoryTheory.Limits.equalizer I.fstPiMap I.sndPiMap
--|   The multiequalizer is isomorphic to the equalizer of `∏ᶜ I.left ⇉ ∏ᶜ I.right`.
-- total

--| def CategoryTheory.Limits.Multiequalizer.ιPi.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MulticospanShape}
--|    (I : CategoryTheory.Limits.MulticospanIndex J C)
--|    [CategoryTheory.Limits.HasMultiequalizer I]
--|    [CategoryTheory.Limits.HasProduct I.left]
--|    [CategoryTheory.Limits.HasProduct I.right] :
--|    CategoryTheory.Limits.multiequalizer I ⟶ ∏ᶜ I.left
--|   The canonical injection `multiequalizer I ⟶ ∏ᶜ I.left`.
-- total

--| abbrev CategoryTheory.Limits.Multicoequalizer.π.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasMulticoequalizer I] (b : J.R) :
--|    I.right b ⟶ CategoryTheory.Limits.multicoequalizer I
--|   The canonical map from the multiequalizer to the objects on the left.
-- total

--| abbrev CategoryTheory.Limits.Multicoequalizer.multicofork.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasMulticoequalizer I] : CategoryTheory.Limits.Multicofork I
--|   The multicofork associated to the multicoequalizer.
-- total

--| abbrev CategoryTheory.Limits.Multicoequalizer.desc.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasMulticoequalizer I] (W : C)
--|    (k : (b : J.R) → I.right b ⟶ W)
--|    (h :
--|      ∀ (a : J.L),
--|        CategoryTheory.CategoryStruct.comp (I.fst a) (k (J.fst a)) =
--|          CategoryTheory.CategoryStruct.comp (I.snd a) (k (J.snd a))) :
--|    CategoryTheory.Limits.multicoequalizer I ⟶ W
--|   Construct a morphism from the multicoequalizer from its universal property.
-- total

--| def CategoryTheory.Limits.Multicoequalizer.isoCoequalizer.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasMulticoequalizer I]
--|    [CategoryTheory.Limits.HasCoproduct I.left]
--|    [CategoryTheory.Limits.HasCoproduct I.right] :
--|    CategoryTheory.Limits.multicoequalizer I ≅
--|      CategoryTheory.Limits.coequalizer I.fstSigmaMap I.sndSigmaMap
--|   The multicoequalizer is isomorphic to the coequalizer of `∐ I.left ⇉ ∐ I.right`.
-- total

--| def CategoryTheory.Limits.Multicoequalizer.sigmaπ.{w, w', v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.Limits.MultispanShape}
--|    (I : CategoryTheory.Limits.MultispanIndex J C)
--|    [CategoryTheory.Limits.HasMulticoequalizer I]
--|    [CategoryTheory.Limits.HasCoproduct I.left]
--|    [CategoryTheory.Limits.HasCoproduct I.right] :
--|    ∐ I.right ⟶ CategoryTheory.Limits.multicoequalizer I
--|   The canonical projection `∐ I.right ⟶ multicoequalizer I`.
-- total

--| def CategoryTheory.Limits.WalkingMultispan.inclusionOfLinearOrder.{w} (ι : Type w)
--|    [LinearOrder ι] :
--|    CategoryTheory.Functor
--|      (CategoryTheory.Limits.WalkingMultispan
--|        (CategoryTheory.Limits.MultispanShape.ofLinearOrder ι))
--|      (CategoryTheory.Limits.WalkingMultispan
--|        (CategoryTheory.Limits.MultispanShape.prod ι))
--|   The inclusion functor `WalkingMultispan (.ofLinearOrder ι) ⥤ WalkingMultispan (.prod ι)`.
-- total

--| def CategoryTheory.Limits.MultispanIndex.toLinearOrder.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type w}
--|    (I :
--|      CategoryTheory.Limits.MultispanIndex (CategoryTheory.Limits.MultispanShape.prod ι)
--|        C)
--|    [LinearOrder ι] :
--|    CategoryTheory.Limits.MultispanIndex
--|      (CategoryTheory.Limits.MultispanShape.ofLinearOrder ι) C
--|   The multispan index for `MultispanShape.ofLinearOrder ι` deduced from a multispan index for
--|   `MultispanShape.prod ι` when `ι` is linearly ordered.
-- total

--| def CategoryTheory.Limits.MultispanIndex.toLinearOrderMultispanIso.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type w}
--|    (I :
--|      CategoryTheory.Limits.MultispanIndex (CategoryTheory.Limits.MultispanShape.prod ι)
--|        C)
--|    [LinearOrder ι] :
--|    (CategoryTheory.Limits.WalkingMultispan.inclusionOfLinearOrder ι).comp I.multispan ≅
--|      I.toLinearOrder.multispan
--|   Given a linearly ordered type `ι` and `I : MultispanIndex (.prod ι) C`, this is the
--|   isomorphism of functors between `WalkingMultispan.inclusionOfLinearOrder ι ⋙ I.multispan` and
--|   `I.toLinearOrder.multispan`.
-- total

--| def CategoryTheory.Limits.Multicofork.toLinearOrder.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type w} [LinearOrder ι]
--|    {I :
--|      CategoryTheory.Limits.MultispanIndex (CategoryTheory.Limits.MultispanShape.prod ι)
--|        C}
--|    (c : CategoryTheory.Limits.Multicofork I) :
--|    CategoryTheory.Limits.Multicofork I.toLinearOrder
--|   The multicofork for `I.toLinearOrder` deduced from a multicofork for `I : MultispanIndex
--|   (.prod ι) C` when `ι` is linearly ordered.
-- total

--| def CategoryTheory.Limits.Multicofork.ofLinearOrder.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type w} [LinearOrder ι]
--|    {I :
--|      CategoryTheory.Limits.MultispanIndex (CategoryTheory.Limits.MultispanShape.prod ι)
--|        C}
--|    (c : CategoryTheory.Limits.Multicofork I.toLinearOrder) (h : I.SymmStruct) :
--|    CategoryTheory.Limits.Multicofork I
--|   The multicofork for `I : MultispanIndex (.prod ι) C` deduced from a multicofork for
--|   `I.toLinearOrder` when `ι` is linearly ordered and `I` is symmetric.
-- total

--| def CategoryTheory.Limits.Multicofork.isColimitToLinearOrder.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type w} [LinearOrder ι]
--|    {I :
--|      CategoryTheory.Limits.MultispanIndex (CategoryTheory.Limits.MultispanShape.prod ι)
--|        C}
--|    (c : CategoryTheory.Limits.Multicofork I) (hc : CategoryTheory.Limits.IsColimit c)
--|    (h : I.SymmStruct) : CategoryTheory.Limits.IsColimit c.toLinearOrder
--|   If `ι` is a linearly ordered type, `I : MultispanIndex (.prod ι) C`, and `c` a colimit
--|   multicofork for `I`, then `c.toLinearOrder` is a colimit multicofork for `I.toLinearOrder`.
-- total

/-! ## Tags of operations not declared in this module -/
