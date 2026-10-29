module

public import Mathlib.CategoryTheory.Functor.Basic
import all Mathlib.CategoryTheory.Functor.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Functor.Basic`

Mirror of `Mathlib.CategoryTheory.Functor.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.CategoryTheory.Functor.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def CategoryTheory.Functor.id.{v₁, u₁} (C : Type u₁)
--|    [CategoryTheory.Category.{v₁, u₁} C] : CategoryTheory.Functor C C
--|   `𝟭 C` is the identity functor on a category `C`.
-- total

--| def CategoryTheory.Functor.toPrefunctor.{v₁, v₂, u₁, u₂} {C : Type u₁}
--|    [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} D] (F : CategoryTheory.Functor C D) : C ⥤q D
--|   The prefunctor between the underlying quivers.
-- total

--| def CategoryTheory.Functor.comp.{v₁, v₂, v₃, u₁, u₂, u₃} {C : Type u₁}
--|    [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} D] {E : Type u₃}
--|    [CategoryTheory.Category.{v₃, u₃} E] (F : CategoryTheory.Functor C D)
--|    (G : CategoryTheory.Functor D E) : CategoryTheory.Functor C E
--|   `F ⋙ G` is the composition of a functor `F` and a functor `G` (`F` first, then `G`).
-- total

/-! ## Tags of operations not declared in this module -/
