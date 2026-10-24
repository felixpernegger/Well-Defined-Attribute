import Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.Lattice
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
import WellDefinedMathlib.Mathlib.Data.Finset.Prod
import WellDefinedMathlib.Mathlib.Data.Fintype.Card
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Algebra.Hom`

Mirror of `Mathlib.Algebra.Algebra.Hom` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Algebra.Hom`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def AlgHom.ofClass.{u_1, u_2, u_3, u_5} {R : Type u_1} {A : Type u_2} {B : Type u_3}
--|    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
--|    {F : Type u_5} [FunLike F A B] [AlgHomClass F R A B] (f : F) : A →ₐ[R] B
--|   Turn an element of a type `F` satisfying `AlgHomClass F α β` into an actual `AlgHom`. This is
--|   declared as the default coercion from `F` to `α →+* β`.
-- total

--| def AlgHomClass.toAlgHom.{u_1, u_2, u_3, u_5} {R : Type u_1} {A : Type u_2} {B : Type u_3}
--|    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
--|    {F : Type u_5} [FunLike F A B] [AlgHomClass F R A B] (f : F) : A →ₐ[R] B
--|   **Alias** of `AlgHom.ofClass`.
--|
--|   ---
--|
--|   Turn an element of a type `F` satisfying `AlgHomClass F α β` into an actual `AlgHom`. This is
--|   declared as the default coercion from `F` to `α →+* β`.
-- total

--| instance AlgHom.funLike.{u, v, w} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R]
--|    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] : FunLike (A →ₐ[R] B) A B

--| def AlgHom.Simps.apply.{u, v, w} {R : Type u} {α : Type v} {β : Type w} [CommSemiring R]
--|    [Semiring α] [Semiring β] [Algebra R α] [Algebra R β] (f : α →ₐ[R] β) : α → β
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def AlgHom.toMonoidHom'.{u, v, w} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R]
--|    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) : A →* B
--|   Turn an algebra homomorphism into the corresponding multiplicative monoid homomorphism.
-- total

--| instance AlgHom.coeOutMonoidHom.{u, v, w} {R : Type u} {A : Type v} {B : Type w}
--|    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] :
--|    CoeOut (A →ₐ[R] B) (A →* B)

--| def AlgHom.toAddMonoidHom'.{u, v, w} {R : Type u} {A : Type v} {B : Type w}
--|    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
--|    (f : A →ₐ[R] B) : A →+ B
--|   Turn an algebra homomorphism into the corresponding additive monoid homomorphism.
-- total

--| instance AlgHom.coeOutAddMonoidHom.{u, v, w} {R : Type u} {A : Type v} {B : Type w}
--|    [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] :
--|    CoeOut (A →ₐ[R] B) (A →+ B)

--| def AlgHom.mk'.{u, v, w} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R]
--|    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (f : A →+* B)
--|    (h : ∀ (c : R) (x : A), f (c • x) = c • f x) : A →ₐ[R] B
--|   If a `RingHom` is `R`-linear, then it is an `AlgHom`.
-- total

--| def AlgHom.id.{u, v} (R : Type u) (A : Type v) [CommSemiring R] [Semiring A]
--|    [Algebra R A] : A →ₐ[R] A
--|   Identity map as an `AlgHom`.
-- total

--| def AlgHom.comp.{u, v, w, u₁} {R : Type u} {A : Type v} {B : Type w} {C : Type u₁}
--|    [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Algebra R A] [Algebra R B]
--|    [Algebra R C] (φ₁ : B →ₐ[R] C) (φ₂ : A →ₐ[R] B) : A →ₐ[R] C
--|   If `φ₁` and `φ₂` are `R`-algebra homomorphisms with the domain of `φ₁` equal to the codomain
--|   of `φ₂`, then `φ₁.comp φ₂` is the algebra homomorphism `x ↦ φ₁ (φ₂ x)`.
-- total

--| def AlgHom.toLinearMap.{u, v, w} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R]
--|    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) : A →ₗ[R] B
--|   R-Alg ⥤ R-Mod
-- total

--| def AlgHom.ofLinearMap.{u, v, w} {R : Type u} {A : Type v} {B : Type w} [CommSemiring R]
--|    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (f : A →ₗ[R] B)
--|    (map_one : f 1 = 1) (map_mul : ∀ (x y : A), f (x * y) = f x * f y) : A →ₐ[R] B
--|   Promote a `LinearMap` to an `AlgHom` by supplying proofs about the behavior on `1` and `*`.
-- total

--| instance AlgHom.End.{u, v} {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] : Monoid (A →ₐ[R] A)

--| def AlgHom.toEnd.{u, v} {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
--|    [Algebra R A] : (A →ₐ[R] A) →* Module.End R A
--|   `AlgHom.toLinearMap` as a `MonoidHom`.
-- total

--| def IsScalarTower.toAlgHom.{u_1, u_2, u_3} (R : Type u_1) (S : Type u_2) (A : Type u_3)
--|    [CommSemiring R] [CommSemiring S] [Semiring A] [Algebra R S] [Algebra S A]
--|    [Algebra R A] [IsScalarTower R S A] : S →ₐ[R] A
--|   In a tower, the canonical map from the middle element to the top element is an algebra
--|   homomorphism over the bottom element.
-- total

--| def Algebra.algHom.{u_1, u_2, u_3} (R : Type u_1) (S : Type u_2) (A : Type u_3)
--|    [CommSemiring R] [CommSemiring S] [Semiring A] [Algebra R S] [Algebra S A]
--|    [Algebra R A] [IsScalarTower R S A] : S →ₐ[R] A
--|   The algebra morphism underlying `algebraMap`.
-- total

--| def RingHom.toNatAlgHom.{u_1, u_2} {R : Type u_1} {S : Type u_2} [Semiring R] [Semiring S]
--|    (f : R →+* S) : R →ₐ[ℕ] S
--|   Reinterpret a `RingHom` as an `ℕ`-algebra homomorphism.
-- total

--| def RingHom.equivNatAlgHom.{u_1, u_2} (R : Type u_1) (S : Type u_2) [Semiring R]
--|    [Semiring S] : (R →+* S) ≃ (R →ₐ[ℕ] S)
--|   Ring homomorphisms are the same as `ℕ`-algebra homomorphisms.
-- total

--| def RingHom.toIntAlgHom.{u_1, u_2} {R : Type u_1} {S : Type u_2} [Ring R] [Ring S]
--|    (f : R →+* S) : R →ₐ[ℤ] S
--|   Reinterpret a `RingHom` as a `ℤ`-algebra homomorphism.
-- total

--| def RingHom.equivIntAlgHom.{u_1, u_2} (R : Type u_1) (S : Type u_2) [Ring R] [Ring S] :
--|    (R →+* S) ≃ (R →ₐ[ℤ] S)
--|   Ring homomorphisms are the same as `ℤ`-algebra homomorphisms.
-- total

--| def Algebra.ofId.{u, v} (R : Type u) (A : Type v) [CommSemiring R] [Semiring A]
--|    [Algebra R A] : R →ₐ[R] A
--|   `AlgebraMap` as an `AlgHom`.
-- total

--| instance Algebra.instMulDistribMulActionAlgHomUnits.{u, v} {R : Type u} (A : Type v)
--|    [CommSemiring R] [Semiring A] [Algebra R A] : MulDistribMulAction (A →ₐ[R] A) Aˣ

--| def MulSemiringAction.toAlgHom.{u_1, u_2, u_3} {M : Type u_1} (R : Type u_2)
--|    (A : Type u_3) [CommSemiring R] [Semiring A] [Algebra R A] [Monoid M]
--|    [MulSemiringAction M A] [SMulCommClass M R A] (m : M) : A →ₐ[R] A
--|   Each element of the monoid defines an algebra homomorphism.
--|
--|   This is a stronger version of `MulSemiringAction.toRingHom` and `DistribSMul.toLinearMap`.
-- total

--| instance uniqueOfRight.{u_1, u_2, u_3} {R : Type u_1} {S : Type u_2} {T : Type u_3}
--|    [CommSemiring R] [Semiring S] [Semiring T] [Algebra R S] [Algebra R T]
--|    [Subsingleton T] : Unique (S →ₐ[R] T)

/-! ## Tags of operations not declared in this module -/
