module

public import Mathlib.CategoryTheory.Sites.Over
import all Mathlib.CategoryTheory.Sites.Over
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Mathlib.CategoryTheory.Sites.Grothendieck
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Sites.Over`

Mirror of `Mathlib.CategoryTheory.Sites.Over` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.CategoryTheory.Sites.Over`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CategoryTheory.Presieve.overEquiv.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : C} (Y : CategoryTheory.Over X) :
--|    CategoryTheory.Presieve Y ≃o CategoryTheory.Presieve Y.left
--|   The equivalence `Presieve Y ≃ Presieve Y.left` for all `Y : Over X`.
-- total

--| def CategoryTheory.Sieve.overEquiv.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    {X : C} (Y : CategoryTheory.Over X) :
--|    CategoryTheory.Sieve Y ≃o CategoryTheory.Sieve Y.left
--|   The equivalence `Sieve Y ≃ Sieve Y.left` for all `Y : Over X`.
-- total

--| abbrev CategoryTheory.Precoverage.over.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    (X : C) (J : CategoryTheory.Precoverage C) :
--|    CategoryTheory.Precoverage (CategoryTheory.Over X)
--|   The precoverage on `Over X` for any `X : C` that is induced by a precoverage on `C`.
-- total

--| def CategoryTheory.GrothendieckTopology.over.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (X : C) : CategoryTheory.GrothendieckTopology (CategoryTheory.Over X)
--|   The Grothendieck topology on the category `Over X` for any `X : C` that is induced by a
--|   Grothendieck topology on `C`.
-- total

--| abbrev CategoryTheory.GrothendieckTopology.overPullback.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (A : Type u') [CategoryTheory.Category.{v', u'} A] (X : C) :
--|    CategoryTheory.Functor (CategoryTheory.Sheaf J A)
--|      (CategoryTheory.Sheaf (J.over X) A)
--|   The pullback functor `Sheaf J A ⥤ Sheaf (J.over X) A`
-- total

--| abbrev CategoryTheory.GrothendieckTopology.overMapPullback.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (A : Type u') [CategoryTheory.Category.{v', u'} A] {X Y : C} (f : X ⟶ Y) :
--|    CategoryTheory.Functor (CategoryTheory.Sheaf (J.over Y) A)
--|      (CategoryTheory.Sheaf (J.over X) A)
--|   The pullback functor `Sheaf (J.over Y) A ⥤ Sheaf (J.over X) A` induced by a morphism `f : X ⟶
--|   Y`.
-- total

--| def CategoryTheory.GrothendieckTopology.overMapPullbackCongr.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (A : Type u') [CategoryTheory.Category.{v', u'} A] {X Y : C} {f g : X ⟶ Y}
--|    (h : f = g) : J.overMapPullback A f ≅ J.overMapPullback A g
--|   Two identical morphisms give isomorphic `overMapPullback` functors on sheaves.
-- total

--| def CategoryTheory.GrothendieckTopology.overMapPullbackId.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (A : Type u') [CategoryTheory.Category.{v', u'} A] (X : C) :
--|    J.overMapPullback A (CategoryTheory.CategoryStruct.id X) ≅
--|      CategoryTheory.Functor.id (CategoryTheory.Sheaf (J.over X) A)
--|   Applying `overMapPullback` to the identity map gives the identity functor.
-- total

--| def CategoryTheory.GrothendieckTopology.overMapPullbackComp.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (J : CategoryTheory.GrothendieckTopology C)
--|    (A : Type u') [CategoryTheory.Category.{v', u'} A] {X Y Z : C} (f : X ⟶ Y)
--|    (g : Y ⟶ Z) :
--|    (J.overMapPullback A g).comp (J.overMapPullback A f) ≅
--|      J.overMapPullback A (CategoryTheory.CategoryStruct.comp f g)
--|   The composition of two `overMapPullback` functors identifies to `overMapPullback` for the
--|   composition.
-- total

--| abbrev CategoryTheory.Sheaf.over.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {A : Type u'} [CategoryTheory.Category.{v', u'} A] (F : CategoryTheory.Sheaf J A)
--|    (X : C) : CategoryTheory.Sheaf (J.over X) A
--|   Given `F : Sheaf J A` and `X : C`, this is the pullback of `F` on `J.over X`.
-- total

--| def CategoryTheory.Sheaf.pushforwardOverMapIso.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {A : Type u'} [CategoryTheory.Category.{v', u'} A] (F : CategoryTheory.Sheaf J A)
--|    {X Y : C} (f : X ⟶ Y) :
--|    ((CategoryTheory.Over.map f).sheafPushforwardContinuous A (J.over X) (J.over Y)).obj
--|        (F.over Y) ≅
--|      F.over X
--|   For `f : X ⟶ Y`, `F.over Y` viewed as a sheaf on `Over X` is isomorphic to `F.Over X`.
-- total

--| def CategoryTheory.Sheaf.toPushforwardOverPullback.{v', v, u', u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : CategoryTheory.GrothendieckTopology C}
--|    {A : Type u'} [CategoryTheory.Category.{v', u'} A]
--|    [CategoryTheory.Limits.HasPullbacks C] (F : CategoryTheory.Sheaf J A) {X Y : C}
--|    (f : X ⟶ Y) :
--|    F.over Y ⟶
--|      ((CategoryTheory.Over.pullback f).sheafPushforwardContinuous A (J.over Y)
--|            (J.over X)).obj
--|        (F.over X)
--|   For `f : X ⟶ Y`, this is the morphism from `F.over Y` to the pushforward of `F.over X` along
--|   `Over.pullback f` induced by `Limits.pullback.fst`.
-- total

/-! ## Tags of operations not declared in this module -/
