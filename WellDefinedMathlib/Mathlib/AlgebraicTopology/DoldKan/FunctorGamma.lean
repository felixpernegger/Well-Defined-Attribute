module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import all Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Homology.HomologicalComplex
public import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.AlgebraicTopology.DoldKan.FunctorGamma`

Mirror of `Mathlib.AlgebraicTopology.DoldKan.FunctorGamma` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicTopology.DoldKan.FunctorGamma`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def AlgebraicTopology.DoldKan.Isδ₀ {Δ Δ' : SimplexCategory} (i : Δ' ⟶ Δ)
--|    [CategoryTheory.Mono i] : Prop
--|   `Isδ₀ i` is a simple condition used to check whether a monomorphism `i` in `SimplexCategory`
--|   identifies to the coface map `δ 0`.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.Obj.summand.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ)
--|    (A : CategoryTheory.SimplicialObject.Splitting.IndexSet Δ) : C
--|   In the definition of `(Γ₀.obj K).obj Δ` as a direct sum indexed by `A : Splitting.IndexSet Δ`,
--|   the summand `summand K Δ A` is `K.X A.1.len`.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.Obj.obj₂.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ)
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] : C
--|   The functor `Γ₀` sends a chain complex `K` to the simplicial object which sends `Δ` to the
--|   direct sum of the objects `summand K Δ A` for all `A : Splitting.IndexSet Δ`
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    (K : ChainComplex C ℕ) {Δ' Δ : SimplexCategory} (i : Δ' ⟶ Δ)
--|    [CategoryTheory.Mono i] : K.X Δ.len ⟶ K.X Δ'.len
--|   A monomorphism `i : Δ' ⟶ Δ` induces a morphism `K.X Δ.len ⟶ K.X Δ'.len` which is the identity
--|   if `Δ = Δ'`, the differential on the complex `K` if `i = δ 0`, and zero otherwise.
-- Documented as the identity, the differential for `δ 0`, and zero otherwise: the zero map
-- (`mapMono_eq_zero`) is part of the construction of `Γ₀`, not a junk value.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.Obj.map.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] (K : ChainComplex C ℕ)
--|    {Δ' Δ : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
--|    AlgebraicTopology.DoldKan.Γ₀.Obj.obj₂ K Δ ⟶
--|      AlgebraicTopology.DoldKan.Γ₀.Obj.obj₂ K Δ'
--|   The simplicial morphism on the simplicial object `Γ₀.obj K` induced by a morphism `Δ' → Δ` in
--|   `SimplexCategory` is defined on each summand associated to an `A : Splitting.IndexSet Δ` in
--|   terms of the epi-mono factorisation of `θ ≫ A.e`.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.obj.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] (K : ChainComplex C ℕ) :
--|    CategoryTheory.SimplicialObject C
--|   The functor `Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C`, on objects.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.splitting.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] (K : ChainComplex C ℕ) :
--|    (AlgebraicTopology.DoldKan.Γ₀.obj K).Splitting
--|   By construction, the simplicial `Γ₀.obj K` is equipped with a splitting.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.map.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] {K K' : ChainComplex C ℕ}
--|    (f : K ⟶ K') :
--|    AlgebraicTopology.DoldKan.Γ₀.obj K ⟶ AlgebraicTopology.DoldKan.Γ₀.obj K'
--|   The functor `Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C`, on morphisms.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀'.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] :
--|    CategoryTheory.Functor (ChainComplex C ℕ) (CategoryTheory.SimplicialObject.Split C)
--|   The functor `Γ₀' : ChainComplex C ℕ ⥤ SimplicialObject.Split C` that induces `Γ₀ :
--|   ChainComplex C ℕ ⥤ SimplicialObject C`, which shall be the inverse functor of the Dold-Kan
--|   equivalence for abelian or pseudo-abelian categories.
-- total

--| def AlgebraicTopology.DoldKan.Γ₀.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] :
--|    CategoryTheory.Functor (ChainComplex C ℕ) (CategoryTheory.SimplicialObject C)
--|   The functor `Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C`, which is the inverse functor of the
--|   Dold-Kan equivalence when `C` is an abelian category, or more generally a pseudoabelian
--|   category.
-- total

--| def AlgebraicTopology.DoldKan.Γ₂.{v_1, u_1} {C : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C]
--|    [CategoryTheory.Limits.HasFiniteCoproducts C] :
--|    CategoryTheory.Functor (CategoryTheory.Idempotents.Karoubi (ChainComplex C ℕ))
--|      (CategoryTheory.Idempotents.Karoubi (CategoryTheory.SimplicialObject C))
--|   The extension of `Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C` on the idempotent completions.
--|   It shall be an equivalence of categories for any additive category `C`.
-- total

/-! ## Tags of operations not declared in this module -/
