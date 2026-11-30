module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Module.Submodule.Map
public import WellDefinedMathlib.Mathlib.CategoryTheory.ConcreteCategory.Forget
public import WellDefinedMathlib.Mathlib.CategoryTheory.Limits.Shapes.Products
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation

/-!
# Well-definedness tags for `Mathlib.Algebra.Category.ModuleCat.Basic`

Mirror of `Mathlib.Algebra.Category.ModuleCat.Basic` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Category.ModuleCat.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance ModuleCat.instCoeSortType.{v, u} (R : Type u) [Ring R] :
--|    CoeSort (ModuleCat R) (Type v)

--| abbrev ModuleCat.of.{v, u} (R : Type u) [Ring R] (X : Type v) [AddCommGroup X] [Module R X] :
--|    ModuleCat R
--|   The object in the category of R-algebras associated to a type equipped with the appropriate
--|   typeclasses. This is the preferred way to construct a term of `ModuleCat R`.
-- total

--| instance ModuleCat.moduleCategory.{v, u} (R : Type u) [Ring R] :
--|    CategoryTheory.Category.{v, max (v + 1) u} (ModuleCat R)

--| instance ModuleCat.instConcreteCategoryLinearMapIdCarrier.{v, u} (R : Type u) [Ring R] :
--|    CategoryTheory.ConcreteCategory (ModuleCat R) fun x1 x2 ↦ ↑x1 →ₗ[R] ↑x2

--| abbrev ModuleCat.Hom.hom.{v, u} {R : Type u} [Ring R] {A B : ModuleCat R} (f : A.Hom B) :
--|    ↑A →ₗ[R] ↑B
--|   Turn a morphism in `ModuleCat` back into a `LinearMap`.
-- total

--| abbrev ModuleCat.ofHom.{v, u} {R : Type u} [Ring R] {X Y : Type v} [AddCommGroup X]
--|    [Module R X] [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) : ↧X ⟶ ↧Y
--|   Typecheck a `LinearMap` as a morphism in `ModuleCat`.
-- total

--| def ModuleCat.Hom.Simps.hom.{v, u} {R : Type u} [Ring R] (A B : ModuleCat R)
--|    (f : A.Hom B) : ↑A →ₗ[R] ↑B
--|   Use the `ConcreteCategory.hom` projection for `@[simps]` lemmas.
-- skip: custom simps projection

--| def ModuleCat.homEquiv.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} :
--|    (M ⟶ N) ≃ (↑M →ₗ[R] ↑N)
--|   `ModuleCat.Hom.hom` bundled as an `Equiv`.
-- total

--| def ModuleCat.equivalenceSemimoduleCat.{v, u} {R : Type u} [Ring R] :
--|    ModuleCat R ≌ SemimoduleCat R
--|   The categorical equivalence between `ModuleCat` and `SemimoduleCat`.
--|
--|   In the inverse direction, data (such as the negation operation) is created which may lead to
--|   diamonds when applied to semi-modules that already have an existing additive group structure.
-- total

--| instance ModuleCat.hasForgetToAddCommGroup.{u, u_1} (R : Type u) [Ring R] :
--|    CategoryTheory.HasForget₂ (ModuleCat R) AddCommGrpCat

--| def LinearEquiv.toModuleIso.{v, u} {R : Type u} [Ring R] {X₁ X₂ : Type v}
--|    {g₁ : AddCommGroup X₁} {g₂ : AddCommGroup X₂} {m₁ : Module R X₁} {m₂ : Module R X₂}
--|    (e : X₁ ≃ₗ[R] X₂) : ↧X₁ ≅ ↧X₂
--|   Build an isomorphism in the category `Module R` from a `LinearEquiv` between `Module`s.
-- total

--| def CategoryTheory.Iso.toLinearEquiv.{u, u_1} {R : Type u} [Ring R] {X Y : ModuleCat R}
--|    (i : X ≅ Y) : ↑X ≃ₗ[R] ↑Y
--|   Build a `LinearEquiv` from an isomorphism in the category `ModuleCat R`.
-- total

--| def linearEquivIsoModuleIso.{u} {R : Type u} [Ring R] {X Y : Type u} [AddCommGroup X]
--|    [AddCommGroup Y] [Module R X] [Module R Y] : (X ≃ₗ[R] Y) ≅ ↧X ≅ ↧Y
--|   linear equivalences between `Module`s are the same as (isomorphic to) isomorphisms in
--|   `ModuleCat`
-- total

--| instance ModuleCat.instAddHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} : Add (M ⟶ N)

--| instance ModuleCat.instZeroHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} : Zero (M ⟶ N)

--| instance ModuleCat.instSMulNatHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} :
--|    SMul ℕ (M ⟶ N)

--| instance ModuleCat.instNegHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} : Neg (M ⟶ N)

--| instance ModuleCat.instSubHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} : Sub (M ⟶ N)

--| instance ModuleCat.instSMulIntHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} :
--|    SMul ℤ (M ⟶ N)

--| instance ModuleCat.instAddCommGroupHom.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} :
--|    AddCommGroup (M ⟶ N)

--| instance ModuleCat.instPreadditive.{v, u} {R : Type u} [Ring R] :
--|    CategoryTheory.Preadditive (ModuleCat R)

--| def ModuleCat.homAddEquiv.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R} :
--|    (M ⟶ N) ≃+ (↑M →ₗ[R] ↑N)
--|   `ModuleCat.Hom.hom` bundled as an additive equivalence.
-- total

--| instance ModuleCat.instSMulHom.{v, u, u_1} {R : Type u} [Ring R] {M N : ModuleCat R}
--|    {S : Type u_1} [Monoid S] [DistribMulAction S ↑N] [SMulCommClass R S ↑N] :
--|    SMul S (M ⟶ N)

--| instance ModuleCat.Hom.instModule.{v, u, u_1} {R : Type u} [Ring R] {M N : ModuleCat R}
--|    {S : Type u_1} [Semiring S] [Module S ↑N] [SMulCommClass R S ↑N] : Module S (M ⟶ N)

--| def ModuleCat.homLinearEquiv.{v, u, u_1} {R : Type u} [Ring R] {M N : ModuleCat R}
--|    {S : Type u_1} [Semiring S] [Module S ↑N] [SMulCommClass R S ↑N] :
--|    (M ⟶ N) ≃ₗ[S] ↑M →ₗ[R] ↑N
--|   `ModuleCat.Hom.hom` bundled as a linear equivalence.
-- total

--| def ModuleCat.Algebra.instModuleCarrier.{v, u, u₀} {S₀ : Type u₀} [CommSemiring S₀]
--|    {S : Type u} [Ring S] [Algebra S₀ S] {M : ModuleCat S} : Module S₀ ↑M
--|   Let `S` be an `S₀`-algebra. Then `S`-modules are modules over `S₀`.
-- total

--| def ModuleCat.Algebra.instLinear.{v, u, u₀} {S₀ : Type u₀} [CommSemiring S₀] {S : Type u}
--|    [Ring S] [Algebra S₀ S] : CategoryTheory.Linear S₀ (ModuleCat S)
--|   Let `S` be an `S₀`-algebra. Then the category of `S`-modules is `S₀`-linear.
-- total

--| instance ModuleCat.instLinear.{v, u} {S : Type u} [CommRing S] :
--|    CategoryTheory.Linear S (ModuleCat S)

--| def ModuleCat.endRingEquiv.{v, u} {R : Type u} [Ring R] (M : ModuleCat R) :
--|    CategoryTheory.End M ≃+* (↑M →ₗ[R] ↑M)
--|   `ModuleCat.Hom.hom` as an isomorphism of rings.
-- total

--| def ModuleCat.smul.{v, u} {R : Type u} [Ring R] (M : ModuleCat R) :
--|    R →+*
--|      CategoryTheory.End ((CategoryTheory.forget₂ (ModuleCat R) AddCommGrpCat).obj M)
--|   The scalar multiplication on an object of `ModuleCat R` considered as a morphism of rings from
--|   `R` to the endomorphisms of the underlying abelian group.
-- total

--| def ModuleCat.smulNatTrans.{u, u_1} (R : Type u) [Ring R] :
--|    R →+* CategoryTheory.End (CategoryTheory.forget₂ (ModuleCat R) AddCommGrpCat)
--|   The scalar multiplication on `ModuleCat R` considered as a morphism of rings to the
--|   endomorphisms of the forgetful functor to `AddCommGrpCat)`.
-- total

--| def ModuleCat.mkOfSMul'.{u, u_1} {R : Type u} [Ring R] {A : AddCommGrpCat} :
--|    (R →+* CategoryTheory.End A) → AddCommGrpCat
--|   Given `A : AddCommGrpCat` and a ring morphism `R →+* End A`, this is a type synonym for `A`,
--|   on which we shall define a structure of `R`-module.
-- total

--| instance ModuleCat.instAddCommGroupCarrierMkOfSMul'.{u, u_1} {R : Type u} [Ring R]
--|    {A : AddCommGrpCat} (φ : R →+* CategoryTheory.End A) :
--|    AddCommGroup ↑(ModuleCat.mkOfSMul' φ)

--| instance ModuleCat.instSMulCarrierMkOfSMul'.{u, u_1} {R : Type u} [Ring R] {A : AddCommGrpCat}
--|    (φ : R →+* CategoryTheory.End A) : SMul R ↑(ModuleCat.mkOfSMul' φ)

--| instance ModuleCat.instModuleCarrierMkOfSMul'.{u, u_1} {R : Type u} [Ring R]
--|    {A : AddCommGrpCat} (φ : R →+* CategoryTheory.End A) :
--|    Module R ↑(ModuleCat.mkOfSMul' φ)

--| abbrev ModuleCat.mkOfSMul.{u, u_1} {R : Type u} [Ring R] {A : AddCommGrpCat}
--|    (φ : R →+* CategoryTheory.End A) : ModuleCat R
--|   Given `A : AddCommGrpCat` and a ring morphism `R →+* End A`, this is an object in `ModuleCat
--|   R`, whose underlying abelian group is `A` and whose scalar multiplication is given by `R`.
-- total

--| def ModuleCat.homMk.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R}
--|    (φ :
--|      (CategoryTheory.forget₂ (ModuleCat R) AddCommGrpCat).obj M ⟶
--|        (CategoryTheory.forget₂ (ModuleCat R) AddCommGrpCat).obj N)
--|    (hφ :
--|      ∀ (r : R),
--|        CategoryTheory.CategoryStruct.comp φ (N.smul r) =
--|          CategoryTheory.CategoryStruct.comp (M.smul r) φ) :
--|    M ⟶ N
--|   Constructor for morphisms in `ModuleCat R` which takes as inputs a morphism between the
--|   underlying objects in `AddCommGrpCat` and the compatibility with the scalar multiplication.
-- total

--| def ModuleCat.isoMk.{v, u} {R : Type u} [Ring R] {M N : ModuleCat R}
--|    (φ :
--|      (CategoryTheory.forget₂ (ModuleCat R) Ab).obj M ≅
--|        (CategoryTheory.forget₂ (ModuleCat R) Ab).obj N)
--|    (hφ :
--|      ∀ (r : R),
--|        CategoryTheory.CategoryStruct.comp φ.hom (N.smul r) =
--|          CategoryTheory.CategoryStruct.comp (M.smul r) φ.hom) :
--|    M ≅ N
--|   Constructor for isomorphisms in `ModuleCat R` taking an isomorphism in `AddCommGrpCat` and a
--|   compatibility condition.
-- total

--| def ModuleCat.ofHom₂.{u, u_1} {R : Type u_1} [CommRing R] {M N P : ModuleCat R}
--|    (f : ↑M →ₗ[R] ↑N →ₗ[R] ↑P) : M ⟶ ↧(N ⟶ P)
--|   Turn a bilinear map into a homomorphism.
-- total

--| def ModuleCat.Hom.hom₂.{u, u_1} {R : Type u_1} [CommRing R] {M N P : ModuleCat R}
--|    (f : M ⟶ ↧(N ⟶ P)) : ↑M →ₗ[R] ↑N →ₗ[R] ↑P
--|   Turn a homomorphism into a bilinear map.
-- total

/-! ## Tags of operations not declared in this module -/
