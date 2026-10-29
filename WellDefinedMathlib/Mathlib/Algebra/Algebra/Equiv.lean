module

public import Mathlib.Algebra.Algebra.Equiv
import all Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom

/-!
# Well-definedness tags for `Mathlib.Algebra.Algebra.Equiv`

Mirror of `Mathlib.Algebra.Algebra.Equiv` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Algebra.Equiv`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def AlgEquiv.ofClass.{u_1, u_2, u_3, u_4} {F : Type u_1} {R : Type u_2} {A : Type u_3}
--|    {B : Type u_4} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
--|    [Algebra R B] [EquivLike F A B] [AlgEquivClass F R A B] (f : F) : A ≃ₐ[R] B
--|   Turn an element of a type `F` satisfying `AlgEquivClass F R A B` into an actual `AlgEquiv`.
--|   This is declared as the default coercion from `F` to `A ≃ₐ[R] B`.
-- total

--| def AlgEquivClass.toAlgEquiv.{u_1, u_2, u_3, u_4} {F : Type u_1} {R : Type u_2}
--|    {A : Type u_3} {B : Type u_4} [CommSemiring R] [Semiring A] [Semiring B]
--|    [Algebra R A] [Algebra R B] [EquivLike F A B] [AlgEquivClass F R A B] (f : F) :
--|    A ≃ₐ[R] B
--|   **Alias** of `AlgEquiv.ofClass`.
--|
--|   ---
--|
--|   Turn an element of a type `F` satisfying `AlgEquivClass F R A B` into an actual `AlgEquiv`.
--|   This is declared as the default coercion from `F` to `A ≃ₐ[R] B`.
-- total

--| instance AlgEquiv.instEquivLike.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂] :
--|    EquivLike (A₁ ≃ₐ[R] A₂) A₁ A₂

--| instance AlgEquiv.instFunLike.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂] :
--|    FunLike (A₁ ≃ₐ[R] A₂) A₁ A₂

--| def AlgEquiv.toLinearEquiv.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₁ ≃ₗ[R] A₂
--|   Forgetting the multiplicative structures, an equivalence of algebras is a linear equivalence.
-- total

--| instance AlgEquiv.instCoeOutLinearEquivId.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁}
--|    {A₂ : Type uA₂} [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁]
--|    [Algebra R A₂] : CoeOut (A₁ ≃ₐ[R] A₂) (A₁ ≃ₗ[R] A₂)

--| instance AlgEquiv.instCoeOutRingEquiv.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁}
--|    {A₂ : Type uA₂} [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁]
--|    [Algebra R A₂] : CoeOut (A₁ ≃ₐ[R] A₂) (A₁ ≃+* A₂)

--| def AlgEquiv.toAlgHom.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₁ →ₐ[R] A₂
--|   Interpret an algebra equivalence as an algebra homomorphism.
--|
--|   This definition is included for symmetry with the other `to*Hom` projections. The `simp`
--|   normal form is to use the coercion of the `AlgHomClass.coeTC` instance.
-- total

--| instance AlgEquiv.instCoeOutAlgHom.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂] :
--|    CoeOut (A₁ ≃ₐ[R] A₂) (A₁ →ₐ[R] A₂)

--| def AlgEquiv.refl.{uR, uA₁} {R : Type uR} {A₁ : Type uA₁} [CommSemiring R] [Semiring A₁]
--|    [Algebra R A₁] : A₁ ≃ₐ[R] A₁
--|   Algebra equivalences are reflexive.
-- total

--| def AlgEquiv.symm.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₂ ≃ₐ[R] A₁
--|   Algebra equivalences are symmetric.
-- total

--| def AlgEquiv.Simps.apply.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₁ → A₂
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def AlgEquiv.Simps.toEquiv.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₁ ≃ A₂
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def AlgEquiv.Simps.symm_apply.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₂ → A₁
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def AlgEquiv.trans.{uR, uA₁, uA₂, uA₃} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    {A₃ : Type uA₃} [CommSemiring R] [Semiring A₁] [Semiring A₂] [Semiring A₃]
--|    [Algebra R A₁] [Algebra R A₂] [Algebra R A₃] (e₁ : A₁ ≃ₐ[R] A₂) (e₂ : A₂ ≃ₐ[R] A₃) :
--|    A₁ ≃ₐ[R] A₃
--|   Algebra equivalences are transitive.
-- total

--| def AlgEquiv.cast.{uR, u_1, u_2} {R : Type uR} [CommSemiring R] {ι : Type u_1}
--|    {A : ι → Type u_2} [(i : ι) → Semiring (A i)] [(i : ι) → Algebra R (A i)] {i j : ι}
--|    (h : i = j) : A i ≃ₐ[R] A j
--|   `Equiv.cast (congrArg _ h)` as an algebra equiv.
--|
--|   Note that unlike `Equiv.cast`, this takes an equality of indices rather than an equality of
--|   types, to avoid having to deal with an equality of the algebraic structure itself.
-- total

--| def AlgEquiv.arrowCongr.{uR, uA₁, uA₂, uA₁', uA₂'} {R : Type uR} {A₁ : Type uA₁}
--|    {A₂ : Type uA₂} {A₁' : Type uA₁'} {A₂' : Type uA₂'} [CommSemiring R] [Semiring A₁]
--|    [Semiring A₂] [Semiring A₁'] [Semiring A₂'] [Algebra R A₁] [Algebra R A₂]
--|    [Algebra R A₁'] [Algebra R A₂'] (e₁ : A₁ ≃ₐ[R] A₁') (e₂ : A₂ ≃ₐ[R] A₂') :
--|    (A₁ →ₐ[R] A₂) ≃ (A₁' →ₐ[R] A₂')
--|   If `A₁` is equivalent to `A₁'` and `A₂` is equivalent to `A₂'`, then the type of maps `A₁
--|   →ₐ[R] A₂` is equivalent to the type of maps `A₁' →ₐ[R] A₂'`.
-- total

--| def AlgEquiv.equivCongr.{uR, uA₁, uA₂, uA₁', uA₂'} {R : Type uR} {A₁ : Type uA₁}
--|    {A₂ : Type uA₂} {A₁' : Type uA₁'} {A₂' : Type uA₂'} [CommSemiring R] [Semiring A₁]
--|    [Semiring A₂] [Semiring A₁'] [Semiring A₂'] [Algebra R A₁] [Algebra R A₂]
--|    [Algebra R A₁'] [Algebra R A₂'] (e : A₁ ≃ₐ[R] A₂) (e' : A₁' ≃ₐ[R] A₂') :
--|    (A₁ ≃ₐ[R] A₁') ≃ A₂ ≃ₐ[R] A₂'
--|   If `A₁` is equivalent to `A₂` and `A₁'` is equivalent to `A₂'`, then the type of maps `A₁
--|   ≃ₐ[R] A₁'` is equivalent to the type of maps `A₂ ≃ₐ[R] A₂'`.
--|
--|   This is the `AlgEquiv` version of `AlgEquiv.arrowCongr`.
-- total

--| def AlgEquiv.ofAlgHom.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (f : A₁ →ₐ[R] A₂) (g : A₂ →ₐ[R] A₁) (h₁ : f.comp g = AlgHom.id R A₂)
--|    (h₂ : g.comp f = AlgHom.id R A₁) : A₁ ≃ₐ[R] A₂
--|   If an algebra morphism has an inverse, it is an algebra isomorphism.
-- total

--| abbrev AlgEquiv.toLinearMap.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (e : A₁ ≃ₐ[R] A₂) : A₁ →ₗ[R] A₂
--|   Interpret an algebra equivalence as a linear map.
-- total

--| def AlgEquiv.ofBijective.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (f : A₁ →ₐ[R] A₂) (hf : Function.Bijective ⇑f) : A₁ ≃ₐ[R] A₂
--|   Promotes a bijective algebra homomorphism to an algebra equivalence.
-- total

--| def AlgEquiv.ofLinearEquiv.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (l : A₁ ≃ₗ[R] A₂) (map_one : l 1 = 1)
--|    (map_mul : ∀ (x y : A₁), l (x * y) = l x * l y) : A₁ ≃ₐ[R] A₂
--|   Upgrade a linear equivalence to an algebra equivalence, given that it distributes over
--|   multiplication and the identity
-- total

--| def AlgEquiv.ofLinearEquiv_symm.aux.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁}
--|    {A₂ : Type uA₂} [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁]
--|    [Algebra R A₂] (l : A₁ ≃ₗ[R] A₂) (map_one : l 1 = 1)
--|    (map_mul : ∀ (x y : A₁), l (x * y) = l x * l y) : A₂ ≃ₐ[R] A₁
--|   Auxiliary definition to avoid looping in `dsimp` with `AlgEquiv.ofLinearEquiv_symm`.
-- skip: auxiliary definition for `dsimp` (implementation detail)

--| def AlgEquiv.ofRingEquiv.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    {f : A₁ ≃+* A₂} (hf : ∀ (x : R), f ((algebraMap R A₁) x) = (algebraMap R A₂) x) :
--|    A₁ ≃ₐ[R] A₂
--|   Promotes a linear `RingEquiv` to an `AlgEquiv`.
-- total

--| instance AlgEquiv.aut.{uR, uA₁} {R : Type uR} {A₁ : Type uA₁} [CommSemiring R] [Semiring A₁]
--|    [Algebra R A₁] : Group (A₁ ≃ₐ[R] A₁)

--| def AlgEquiv.autCongr.{uR, uA₁, uA₂} {R : Type uR} {A₁ : Type uA₁} {A₂ : Type uA₂}
--|    [CommSemiring R] [Semiring A₁] [Semiring A₂] [Algebra R A₁] [Algebra R A₂]
--|    (ϕ : A₁ ≃ₐ[R] A₂) : (A₁ ≃ₐ[R] A₁) ≃* A₂ ≃ₐ[R] A₂
--|   An algebra isomorphism induces a group isomorphism between automorphism groups.
--|
--|   This is a more bundled version of `AlgEquiv.equivCongr`.
-- total

--| instance AlgEquiv.applyMulSemiringAction.{uR, uA₁} {R : Type uR} {A₁ : Type uA₁}
--|    [CommSemiring R] [Semiring A₁] [Algebra R A₁] : MulSemiringAction (A₁ ≃ₐ[R] A₁) A₁

--| instance AlgEquiv.instMulDistribMulActionUnits.{uR, uA₁} {R : Type uR} {A₁ : Type uA₁}
--|    [CommSemiring R] [Semiring A₁] [Algebra R A₁] :
--|    MulDistribMulAction (A₁ ≃ₐ[R] A₁) A₁ˣ

--| def AlgEquiv.toAlgHomHom.{u_1, u_2} (R : Type u_1) (A : Type u_2) [CommSemiring R]
--|    [Semiring A] [Algebra R A] : (A ≃ₐ[R] A) →* A →ₐ[R] A
--|   `AlgEquiv.toAlgHom` as a `MonoidHom`.
-- total

--| def AlgEquiv.toLinearMapHom.{u_1, u_2} (R : Type u_1) (A : Type u_2) [CommSemiring R]
--|    [Semiring A] [Algebra R A] : (A ≃ₐ[R] A) →* Module.End R A
--|   `AlgEquiv.toLinearMap` as a `MonoidHom`.
-- total

--| def AlgEquiv.algHomUnitsEquiv.{u_1, u_2} (R : Type u_1) (S : Type u_2) [CommSemiring R]
--|    [Semiring S] [Algebra R S] : (S →ₐ[R] S)ˣ ≃* S ≃ₐ[R] S
--|   The units group of `S →ₐ[R] S` is `S ≃ₐ[R] S`. See
--|   `LinearMap.GeneralLinearGroup.generalLinearEquiv` for the linear map version.
-- total

--| def RingEquiv.toNatAlgEquiv.{u_1, u_2} {R : Type u_1} {S : Type u_2} [Semiring R]
--|    [Semiring S] (f : R ≃+* S) : R ≃ₐ[ℕ] S
--|   Reinterpret a `RingEquiv` as an `ℕ`-algebra isomorphism.
-- total

--| def RingEquiv.equivNatAlgEquiv.{u_1, u_2} (R : Type u_1) (S : Type u_2) [Semiring R]
--|    [Semiring S] : R ≃+* S ≃ R ≃ₐ[ℕ] S
--|   The equivalence between `RingEquiv` and `ℕ`-algebra isomorphisms.
-- total

--| def RingEquiv.toIntAlgEquiv.{u_1, u_2} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    (f : R ≃+* S) : R ≃ₐ[ℤ] S
--|   Reinterpret a `RingEquiv` as a `ℤ`-algebra isomorphism.
-- total

--| def RingEquiv.equivIntAlgEquiv.{u_1, u_2} (R : Type u_1) (S : Type u_2) [Ring R]
--|    [Ring S] : R ≃+* S ≃ R ≃ₐ[ℤ] S
--|   The equivalence between `RingEquiv` and `ℤ`-algebra isomorphisms.
-- total

--| def MulSemiringAction.toAlgEquiv.{u_1, u_2, u_3} {G : Type u_1} (R : Type u_2)
--|    (A : Type u_3) [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
--|    [MulSemiringAction G A] [SMulCommClass G R A] (g : G) : A ≃ₐ[R] A
--|   Each element of the group defines an algebra equivalence.
--|
--|   This is a stronger version of `MulSemiringAction.toRingEquiv` and
--|   `DistribMulAction.toLinearEquiv`.
-- total

--| def MulSemiringAction.toAlgAut.{u_1, u_2, u_3} (G : Type u_1) (R : Type u_2)
--|    (A : Type u_3) [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
--|    [MulSemiringAction G A] [SMulCommClass G R A] : G →* A ≃ₐ[R] A
--|   Each element of the group defines an algebra equivalence.
--|
--|   This is a stronger version of `MulSemiringAction.toRingAut` and
--|   `DistribMulAction.toModuleEnd`.
-- total

--| instance instUniqueAlgEquivOfSubsingleton.{u_1, u_2, u_3} {R : Type u_1} {S : Type u_2}
--|    {T : Type u_3} [CommSemiring R] [Semiring S] [Semiring T] [Algebra R S]
--|    [Algebra R T] [Subsingleton S] [Subsingleton T] : Unique (S ≃ₐ[R] T)

--| def ULift.algEquiv.{u, v, w} {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] : ULift.{w, v} A ≃ₐ[R] A
--|   The algebra equivalence between `ULift A` and `A`.
-- total

--| def AlgHom.ulift.{u₁, u₂, u₃, u_1, u_2, u_3} {R : Type u_1} {S : Type u_2} {T : Type u_3}
--|    [CommSemiring R] [Semiring S] [Semiring T] [Algebra R S] [Algebra R T]
--|    (f : S →ₐ[R] T) : ULift.{u₁, u_2} S →ₐ[ULift.{u₂, u_1} R] ULift.{u₃, u_3} T
--|   `ULift` is functorial for algebra homomorphisms.
-- total

--| def LinearEquiv.algEquivOfRing.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommSemiring R]
--|    [CommSemiring A] [Algebra R A] (e : R ≃ₗ[R] A) : R ≃ₐ[R] A
--|   If an `R`-algebra `A` is isomorphic to `R` as `R`-module, then the canonical map `R → A` is an
--|   equivalence of `R`-algebras.
--|
--|   Note that if `e : R ≃ₗ[R] A` is the linear equivalence, then this is not the same as the
--|   equivalence of algebras provided here unless `e 1 = 1`.
-- total

--| def LinearEquiv.conjAlgEquiv.{u_1, u_2, u_3, u_4} (R : Type u_1) {S : Type u_2}
--|    {M₁ : Type u_3} {M₂ : Type u_4} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
--|    [AddCommMonoid M₂] [Module R M₂] [Semiring S] [Module S M₁] [Module S M₂]
--|    [SMulCommClass S R M₁] [SMulCommClass S R M₂] [SMul R S] [IsScalarTower R S M₁]
--|    [IsScalarTower R S M₂] (e : M₁ ≃ₗ[S] M₂) : Module.End S M₁ ≃ₐ[R] Module.End S M₂
--|   A linear equivalence of two modules induces an equivalence of algebras of their endomorphisms.
-- total

/-! ## Tags of operations not declared in this module -/
