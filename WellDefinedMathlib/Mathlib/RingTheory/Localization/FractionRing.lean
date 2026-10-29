module

public import Mathlib.RingTheory.Localization.FractionRing
import all Mathlib.RingTheory.Localization.FractionRing
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Localization.FractionRing`

Mirror of `Mathlib.RingTheory.Localization.FractionRing` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.Localization.FractionRing`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev IsFractionRing.{u_6, u_7} (R : Type u_6) [CommSemiring R] (K : Type u_7)
--|    [CommSemiring K] [Algebra R K] : Prop
--|   `IsFractionRing R K` states `K` is the ring of fractions of a commutative ring `R`.
-- total

--| def IsFractionRing.algEquiv.{u_1, u_5, u_6} (R : Type u_1) [CommRing R] (K : Type u_5)
--|    [CommRing K] [Algebra R K] [IsFractionRing R K] (L : Type u_6) [CommRing L]
--|    [Algebra K L] [IsFractionRing K L] : K ≃ₐ[K] L
--|   If `L` is a fraction ring of `K` which is a fraction ring of `R`, the `K`-algebra homomorphism
--|   from `K` to `L` is an isomorphism.
-- total

--| def IsFractionRing.inv.{u_6, u_7} (A : Type u_6) [CommRing A] {K : Type u_7} [CommRing K]
--|    [Algebra A K] [IsFractionRing A K] [IsDomain A] (z : K) : K
--|   The inverse of an element in the field of fractions of an integral domain.
-- The field inverse built for `toField`: undocumented junk `inv 0 = 0` (as `x⁻¹`).
declare_well_defined (A : Type*) [CommRing A] {K : Type*} [CommRing K] [Algebra A K]
    [IsFractionRing A K] [IsDomain A] (z : K) :
  IsFractionRing.inv A z if z ≠ 0

--| abbrev IsFractionRing.toField.{u_4, u_5} (A : Type u_4) [CommRing A] {K : Type u_5}
--|    [CommRing K] [Algebra A K] [IsFractionRing A K] [IsDomain A] : Field K
--|   A `CommRing` `K` which is the localization of an integral domain `R` at `R - {0}` is a field.
--|   See note [reducible non-instances].
-- total

--| def IsFractionRing.lift.{u_4, u_5, u_7} {A : Type u_4} [CommRing A] {K : Type u_5}
--|    [Field K] {L : Type u_7} [Field L] [Algebra A K] [IsFractionRing A K] {g : A →+* L}
--|    (hg : Function.Injective ⇑g) : K →+* L
--|   Given a commutative ring `A` with field of fractions `K`, and an injective ring hom `g : A →+*
--|   L` where `L` is a field, we get a field hom sending `z : K` to `g x * (g y)⁻¹`, where `(x, y)
--|   : A × (NonZeroDivisors A)` are such that `z = f x * (f y)⁻¹`.
-- The injectivity proof argument guards the domain.
-- total

--| def IsFractionRing.liftAlgHom.{u_1, u_4, u_5, u_7} {R : Type u_1} [CommRing R]
--|    {A : Type u_4} [CommRing A] {K : Type u_5} [Field K] {L : Type u_7} [Field L]
--|    [Algebra A K] [IsFractionRing A K] [Algebra R A] [Algebra R K] [IsScalarTower R A K]
--|    [Algebra R L] {g : A →ₐ[R] L} (hg : Function.Injective ⇑g) : K →ₐ[R] L
--|   `AlgHom` version of `IsFractionRing.lift`.
-- The injectivity proof argument guards the domain.
-- total

--| def IsFractionRing.map.{u_8, u_9, u_10, u_11} {A : Type u_8} {B : Type u_9}
--|    {K : Type u_10} {L : Type u_11} [CommRing A] [CommRing B] [IsDomain B] [CommRing K]
--|    [Algebra A K] [IsFractionRing A K] [CommRing L] [Algebra B L] [IsFractionRing B L]
--|    {j : A →+* B} (hj : Function.Injective ⇑j) : K →+* L
--|   Given commutative rings `A, B` where `B` is an integral domain, with fraction rings `K`, `L`
--|   and an injective ring hom `j : A →+* B`, we get a ring hom sending `z : K` to `g (j x) * (g (j
--|   y))⁻¹`, where `(x, y) : A × (NonZeroDivisors A)` are such that `z = f x * (f y)⁻¹`.
-- The injectivity proof argument guards the domain.
-- total

--| def IsFractionRing.ringEquivOfRingEquiv.{u_8, u_9, u_10, u_11} {A : Type u_8}
--|    {K : Type u_9} {B : Type u_10} {L : Type u_11} [CommRing A] [CommRing B]
--|    [CommRing K] [CommRing L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
--|    [IsFractionRing B L] (h : A ≃+* B) : K ≃+* L
--|   Given rings `A, B` and localization maps to their fraction rings `f : A →+* K, g : B →+* L`,
--|   an isomorphism `h : A ≃+* B` induces an isomorphism of fraction rings `K ≃+* L`.
-- total

--| def IsFractionRing.ringEquivOfRingEquivHom.{u_8, u_9} (A : Type u_8) (K : Type u_9)
--|    [CommRing A] [CommRing K] [Algebra A K] [IsFractionRing A K] : (A ≃+* A) →* K ≃+* K
--|   A ring automorphism of a ring induces an ring automorphism of its fraction field.
--|
--|   This is a bundled version of `ringEquivOfRingEquiv`.
-- total

--| def IsFractionRing.semilinearEquivOfRingEquiv.{u_8, u_9, u_10, u_11} {A : Type u_8}
--|    {B : Type u_9} (K : Type u_10) (L : Type u_11) [CommRing A] [CommRing B]
--|    [CommRing K] [CommRing L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
--|    [IsFractionRing B L] (f : A ≃+* B) : K ≃ₛₗ[↑f] L
--|   Given rings `A, B` and localization maps to their fraction rings `f : A →+* K, g : B →+* L`,
--|   an isomorphism `h : A ≃+* B` induces a semilinear equivalence fraction rings `K
--|   ≃ₛₗ[f.toRingHom] L`.
-- total

--| def IsFractionRing.algEquivOfAlgEquiv.{u_8, u_9, u_10, u_11, u_12} {R : Type u_8}
--|    {A : Type u_9} {K : Type u_10} {B : Type u_11} {L : Type u_12} [CommSemiring R]
--|    [CommRing A] [CommRing B] [CommRing K] [CommRing L] [Algebra R A] [Algebra R K]
--|    [Algebra A K] [IsFractionRing A K] [IsScalarTower R A K] [Algebra R B] [Algebra R L]
--|    [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L] (h : A ≃ₐ[R] B) : K ≃ₐ[R] L
--|   Given `R`-algebras `A, B` and localization maps to their fraction rings `f : A →ₐ[R] K, g : B
--|   →ₐ[R] L`, an isomorphism `h : A ≃ₐ[R] B` induces an isomorphism of fraction rings `K ≃ₐ[R] L`.
-- total

--| def IsFractionRing.fieldEquivOfAlgEquiv.{u_8, u_9, u_10, u_12, u_13, u_14} {A : Type u_8}
--|    {B : Type u_9} {C : Type u_10} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
--|    [Algebra A C] (FA : Type u_12) (FB : Type u_13) (FC : Type u_14) [Field FA]
--|    [Field FB] [Field FC] [Algebra A FA] [Algebra B FB] [Algebra C FC]
--|    [IsFractionRing A FA] [IsFractionRing B FB] [IsFractionRing C FC] [Algebra A FB]
--|    [IsScalarTower A B FB] [Algebra A FC] [IsScalarTower A C FC] [Algebra FA FB]
--|    [IsScalarTower A FA FB] [Algebra FA FC] [IsScalarTower A FA FC] (f : B ≃ₐ[A] C) :
--|    FB ≃ₐ[FA] FC
--|   An algebra isomorphism of rings induces an algebra isomorphism of fraction fields.
-- total

--| def IsFractionRing.fieldEquivOfAlgEquivHom.{u_8, u_9, u_10, u_11} {A : Type u_8}
--|    {B : Type u_9} [CommRing A] [CommRing B] [Algebra A B] (K : Type u_10)
--|    (L : Type u_11) [Field K] [Field L] [Algebra A K] [Algebra B L] [IsFractionRing A K]
--|    [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L] [Algebra K L]
--|    [IsScalarTower A K L] : (B ≃ₐ[A] B) →* Gal(L/K)
--|   An algebra automorphism of a ring induces an algebra automorphism of its fraction field.
--|
--|   This is a bundled version of `fieldEquivOfAlgEquiv`.
-- total

--| def IsFractionRing.mulSemiringAction.{u_10, u_12, u_14} (G : Type u_10) (B : Type u_12)
--|    (L : Type u_14) [Group G] [CommRing B] [MulSemiringAction G B] [Field L]
--|    [Algebra B L] [IsFractionRing B L] : MulSemiringAction G L
--|   Given a `MulSemiringAction G B`, extend the action of `G` on `B` to a `MulSemiringAction G L`
--|   on the fraction field `L` of `B`.
-- total

--| abbrev FractionRing.{u_1} (R : Type u_1) [CommRing R] : Type u_1
--|   The fraction ring of a commutative ring `R` as a quotient type.
--|
--|   We instantiate this definition as generally as possible, and assume that the commutative ring
--|   `R` is an integral domain only when this is needed for proving.
--|
--|   In this generality, this construction is also known as the *total fraction ring* of `R`.
-- total

--| instance FractionRing.unique.{u_1} (R : Type u_1) [CommRing R] [Subsingleton R] :
--|    Unique (FractionRing R)

--| instance FractionRing.field.{u_4} (A : Type u_4) [CommRing A] [IsDomain A] :
--|    Field (FractionRing A)

--| abbrev FractionRing.liftAlgebra.{u_1, u_5} (R : Type u_1) [CommRing R] (K : Type u_5)
--|    [Field K] [Algebra R K] [FaithfulSMul R K] : Algebra (FractionRing R) K
--|   This is not an instance because it creates a diamond when `K = FractionRing R`. Should usually
--|   be introduced locally along with `isScalarTower_liftAlgebra` See note [reducible non-
--|   instances].
-- `[FaithfulSMul R K]` guards the injectivity.
-- total

--| def FractionRing.algEquiv.{u_4, u_6} (A : Type u_4) [CommRing A] (K : Type u_6)
--|    [CommRing K] [Algebra A K] [IsFractionRing A K] : FractionRing A ≃ₐ[A] K
--|   Given a ring `A` and a localization map to a fraction ring `f : A →+* K`, we get an
--|   `A`-isomorphism between the fraction ring of `A` as a quotient type and `K`.
-- total

/-! ## Tags of operations not declared in this module -/
