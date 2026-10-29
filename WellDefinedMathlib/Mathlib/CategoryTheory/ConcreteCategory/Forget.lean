module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
import all Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.CategoryTheory.Discrete.Basic
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.ConcreteCategory.Forget`

Mirror of `Mathlib.CategoryTheory.ConcreteCategory.Forget` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.CategoryTheory.ConcreteCategory.Forget`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev CategoryTheory.forget.{w, v_1, u_1, u_2} (C : Type u_1)
--|    [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)}
--|    {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))]
--|    [CategoryTheory.ConcreteCategory C FC] : CategoryTheory.Functor C (Type w)
--|   The forgetful functor from a concrete category to the category of types.
-- total

--| abbrev CategoryTheory.forget₂.{w, v_1, u_1, u_2, v_2, u_3, u_4} (C : Type u_1)
--|    [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)}
--|    {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))]
--|    [CategoryTheory.ConcreteCategory C FC] (D : Type u_3)
--|    [CategoryTheory.Category.{v_2, u_3} D] {FD : outParam (D → D → Type u_4)}
--|    {CD : outParam (D → Type w)} [outParam ((X Y : D) → FunLike (FD X Y) (CD X) (CD Y))]
--|    [CategoryTheory.ConcreteCategory D FD] [CategoryTheory.HasForget₂ C D] :
--|    CategoryTheory.Functor C D
--|   The forgetful functor `C ⥤ D` between concrete categories for which we have an instance
--|   `HasForget₂ C`.
-- total

--| instance CategoryTheory.InducedCategory.hasForget₂.{w, u_1, v_2, u_3, u_4} {C : Type u_1}
--|    {D : Type u_3} [CategoryTheory.Category.{v_2, u_3} D]
--|    {FD : outParam (D → D → Type u_4)} {CD : outParam (D → Type w)}
--|    [outParam ((X Y : D) → FunLike (FD X Y) (CD X) (CD Y))]
--|    [CategoryTheory.ConcreteCategory D FD] (f : C → D) :
--|    CategoryTheory.HasForget₂ (CategoryTheory.InducedCategory D f) D

--| instance CategoryTheory.ObjectProperty.FullSubcategory.hasForget₂.{w, v_1, u_1, u_2}
--|    {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C]
--|    {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)}
--|    [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))]
--|    [CategoryTheory.ConcreteCategory C FC] (P : CategoryTheory.ObjectProperty C) :
--|    CategoryTheory.HasForget₂ P.FullSubcategory C

--| def CategoryTheory.FullSubcategory.hasForget₂.{w, v_1, u_1, u_2} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)}
--|    {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))]
--|    [CategoryTheory.ConcreteCategory C FC] (P : CategoryTheory.ObjectProperty C) :
--|    CategoryTheory.HasForget₂ P.FullSubcategory C
--|   **Alias** of `CategoryTheory.ObjectProperty.FullSubcategory.hasForget₂`.
-- total

--| def CategoryTheory.HasForget₂.mk'.{w, v_1, u_1, u_2, v_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)}
--|    {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))]
--|    [CategoryTheory.ConcreteCategory C FC] {D : Type u_3}
--|    [CategoryTheory.Category.{v_2, u_3} D] {FD : outParam (D → D → Type u_4)}
--|    {CD : outParam (D → Type w)} [outParam ((X Y : D) → FunLike (FD X Y) (CD X) (CD Y))]
--|    [CategoryTheory.ConcreteCategory D FD] (obj : C → D)
--|    (h_obj :
--|      ∀ (X : C),
--|        (CategoryTheory.forget D).obj (obj X) = (CategoryTheory.forget C).obj X)
--|    (map : {X Y : C} → (X ⟶ Y) → (obj X ⟶ obj Y))
--|    (h_map :
--|      ∀ {X Y : C} {f : X ⟶ Y},
--|        (CategoryTheory.forget D).map (map f) ≍ (CategoryTheory.forget C).map f) :
--|    CategoryTheory.HasForget₂ C D
--|   In order to construct a “partially forgetting” functor, we do not need to verify functor laws;
--|   it suffices to ensure that compositions agree with `forget₂ C D ⋙ forget D = forget C`.
-- total

--| def CategoryTheory.HasForget₂.trans.{w, v_1, u_1, u_2, v_2, u_3, u_4, v_3, u_5, u_6}
--|    (C : Type u_1) [CategoryTheory.Category.{v_1, u_1} C]
--|    {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)}
--|    [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))]
--|    [CategoryTheory.ConcreteCategory C FC] (D : Type u_3)
--|    [CategoryTheory.Category.{v_2, u_3} D] {FD : outParam (D → D → Type u_4)}
--|    {CD : outParam (D → Type w)} [outParam ((X Y : D) → FunLike (FD X Y) (CD X) (CD Y))]
--|    [CategoryTheory.ConcreteCategory D FD] (E : Type u_5)
--|    [CategoryTheory.Category.{v_3, u_5} E] {FE : outParam (E → E → Type u_6)}
--|    {CE : outParam (E → Type w)} [outParam ((X Y : E) → FunLike (FE X Y) (CE X) (CE Y))]
--|    [CategoryTheory.ConcreteCategory E FE] [CategoryTheory.HasForget₂ C D]
--|    [CategoryTheory.HasForget₂ D E] : CategoryTheory.HasForget₂ C E
--|   Composition of `HasForget₂` instances.
-- total

/-! ## Tags of operations not declared in this module -/
