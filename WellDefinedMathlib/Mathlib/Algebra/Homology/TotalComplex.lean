module

public import Mathlib.Algebra.Homology.TotalComplex
import all Mathlib.Algebra.Homology.TotalComplex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Homology.HomologicalComplex
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Homology.TotalComplex`

Mirror of `Mathlib.Algebra.Homology.TotalComplex` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Homology.TotalComplex`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev HomologicalComplex₂.HasTotal.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] : Prop
--|   A bicomplex has a total bicomplex if for any `i₁₂ : I₁₂`, the coproduct of the objects `(K.X
--|   i₁).X i₂` such that `ComplexShape.π c₁ c₂ c₁₂ ⟨i₁, i₂⟩ = i₁₂` exists.
-- total

--| def HomologicalComplex₂.d₁.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁ : I₁) (i₂ : I₂)
--|    (i₁₂ : I₁₂) : (K.X i₁).X i₂ ⟶ K.toGradedObject.mapObj (c₁.π c₂ c₁₂) i₁₂
--|   The horizontal differential in the total complex on a given summand.
-- A component of the differential; `0` off the shape is the honest component.
-- total

--| def HomologicalComplex₂.d₂.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁ : I₁) (i₂ : I₂)
--|    (i₁₂ : I₁₂) : (K.X i₁).X i₂ ⟶ K.toGradedObject.mapObj (c₁.π c₂ c₁₂) i₁₂
--|   The vertical differential in the total complex on a given summand.
-- A component of the differential; `0` off the shape is the honest component.
-- total

--| def HomologicalComplex₂.D₁.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁₂ i₁₂' : I₁₂) :
--|    K.toGradedObject.mapObj (c₁.π c₂ c₁₂) i₁₂ ⟶
--|      K.toGradedObject.mapObj (c₁.π c₂ c₁₂) i₁₂'
--|   The horizontal differential in the total complex.
-- A component of the differential; `0` off the shape is the honest component.
-- total

--| def HomologicalComplex₂.D₂.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁₂ i₁₂' : I₁₂) :
--|    K.toGradedObject.mapObj (c₁.π c₂ c₁₂) i₁₂ ⟶
--|      K.toGradedObject.mapObj (c₁.π c₂ c₁₂) i₁₂'
--|   The vertical differential in the total complex.
-- A component of the differential; `0` off the shape is the honest component.
-- total

--| def HomologicalComplex₂.total.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] :
--|    HomologicalComplex C c₁₂
--|   The total complex of a bicomplex.
-- total

--| def HomologicalComplex₂.ιTotal.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁ : I₁) (i₂ : I₂)
--|    (i₁₂ : I₁₂) (h : c₁.π c₂ c₁₂ (i₁, i₂) = i₁₂) : (K.X i₁).X i₂ ⟶ (K.total c₁₂).X i₁₂
--|   The inclusion of a summand in the total complex.
-- total

--| def HomologicalComplex₂.ιTotalOrZero.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] (i₁ : I₁) (i₂ : I₂)
--|    (i₁₂ : I₁₂) : (K.X i₁).X i₂ ⟶ (K.total c₁₂).X i₁₂
--|   The inclusion of a summand in the total complex, or zero if the degrees do not match.
-- `0` if the degrees do not match is documented and is the honest component.
-- total

--| def HomologicalComplex₂.totalDesc.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} (K : HomologicalComplex₂ C c₁ c₂) {c₁₂ : ComplexShape I₁₂}
--|    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂] {A : C} {i₁₂ : I₁₂}
--|    (f : (i₁ : I₁) → (i₂ : I₂) → c₁.π c₂ c₁₂ (i₁, i₂) = i₁₂ → ((K.X i₁).X i₂ ⟶ A)) :
--|    (K.total c₁₂).X i₁₂ ⟶ A
--|   Given a bicomplex `K`, this is a constructor for morphisms from `(K.total c₁₂).X i₁₂`.
-- total

--| def HomologicalComplex₂.total.map.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} {K L : HomologicalComplex₂ C c₁ c₂} (φ : K ⟶ L)
--|    (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
--|    [K.HasTotal c₁₂] [L.HasTotal c₁₂] : K.total c₁₂ ⟶ L.total c₁₂
--|   The morphism `K.total c₁₂ ⟶ L.total c₁₂` of homological complexes induced by a morphism of
--|   bicomplexes `K ⟶ L`.
-- total

--| def HomologicalComplex₂.total.mapIso.{v_1, u_1, u_2, u_3, u_4} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} {c₁ : ComplexShape I₁}
--|    {c₂ : ComplexShape I₂} {K L : HomologicalComplex₂ C c₁ c₂} (e : K ≅ L)
--|    (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
--|    [K.HasTotal c₁₂] [L.HasTotal c₁₂] : K.total c₁₂ ≅ L.total c₁₂
--|   The isomorphism `K.total c₁₂ ≅ L.total c₁₂` of homological complexes induced by an isomorphism
--|   of bicomplexes `K ≅ L`.
-- total

--| def HomologicalComplex₂.totalFunctor.{v_1, u_1, u_2, u_3, u_4} (C : Type u_1)
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    {I₁ : Type u_2} {I₂ : Type u_3} {I₁₂ : Type u_4} (c₁ : ComplexShape I₁)
--|    (c₂ : ComplexShape I₂) (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]
--|    [DecidableEq I₁₂] [∀ (K : HomologicalComplex₂ C c₁ c₂), K.HasTotal c₁₂] :
--|    CategoryTheory.Functor (HomologicalComplex₂ C c₁ c₂) (HomologicalComplex C c₁₂)
--|   The functor which sends a bicomplex to its total complex.
-- total

/-! ## Tags of operations not declared in this module -/
