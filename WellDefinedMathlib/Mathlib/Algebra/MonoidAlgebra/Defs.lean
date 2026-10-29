module

public import Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.Algebra.MonoidAlgebra.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.MonoidAlgebra.Defs`

Mirror of `Mathlib.Algebra.MonoidAlgebra.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.MonoidAlgebra.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MonoidAlgebra.coeffEquiv.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] :
--|    MonoidAlgebra R M ≃ (M →₀ R)
--|   `MonoidAlgebra.coeff` as an equiv.
-- total

--| def AddMonoidAlgebra.coeffEquiv.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] :
--|    AddMonoidAlgebra R M ≃ (M →₀ R)
--|   `AddMonoidAlgebra.coeff` as an equiv.
-- total

--| instance AddMonoidAlgebra.instUnique.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [Subsingleton R] : Unique (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.instUnique.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [Subsingleton R] : Unique (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.instAddMonoid.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] :
--|    AddMonoid (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.instAddMonoid.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] :
--|    AddMonoid (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.instAddCommMonoid.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] : AddCommMonoid (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.instAddCommMonoid.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] : AddCommMonoid (MonoidAlgebra R M)

--| def MonoidAlgebra.coeffAddEquiv.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] :
--|    MonoidAlgebra R M ≃+ (M →₀ R)
--|   `MonoidAlgebra.coeff` as an `AddEquiv`.
-- total

--| def AddMonoidAlgebra.coeffAddEquiv.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] :
--|    AddMonoidAlgebra R M ≃+ (M →₀ R)
--|   `AddMonoidAlgebra.coeff` as an `AddEquiv`.
-- total

--| def MonoidAlgebra.single.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] (m : M)
--|    (r : R) : MonoidAlgebra R M
--|   `MonoidAlgebra.single m r` for `m : M`, `r : R` is the element `rm : R[M]`.
-- total

--| def AddMonoidAlgebra.single.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] (m : M)
--|    (r : R) : AddMonoidAlgebra R M
--|   `AddMonoidAlgebra.single m r` for `m : M`, `r : R` is the element `rm : R[M]`.
-- total

--| def MonoidAlgebra.erase.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] (m : M)
--|    (x : MonoidAlgebra R M) : MonoidAlgebra R M
--|   Remove a term from an element of the monoid algebra.
-- total

--| def AddMonoidAlgebra.erase.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] (m : M)
--|    (x : AddMonoidAlgebra R M) : AddMonoidAlgebra R M
--|   Remove a term from an element of the additive monoid algebra.
-- total

--| def MonoidAlgebra.update.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] (m : M)
--|    (r : R) (x : MonoidAlgebra R M) : MonoidAlgebra R M
--|   Replace the `m`-th coefficient of an element `x` of the monoid algebra by a given value `r :
--|   R`. If `r = 0`, this is equal to `x.erase m`.
-- total

--| def AddMonoidAlgebra.update.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] (m : M)
--|    (r : R) (x : AddMonoidAlgebra R M) : AddMonoidAlgebra R M
--|   Replace the `m`-th coefficient of an element `x` of the monoid algebra by a given value `r :
--|   R`. If `r = 0`, this is equal to `x.erase m`.
-- total

--| instance MonoidAlgebra.smulZeroClass.{u_1, u_4, u_8} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    {A : Type u_8} [SMulZeroClass A R] : SMulZeroClass A (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.smulZeroClass.{u_1, u_4, u_8} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] {A : Type u_8} [SMulZeroClass A R] :
--|    SMulZeroClass A (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.distribSMul.{u_1, u_4, u_5} {R : Type u_1} {M : Type u_4} {N : Type u_5}
--|    [Semiring R] [DistribSMul N R] : DistribSMul N (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.distribSMul.{u_1, u_4, u_5} {R : Type u_1} {M : Type u_4}
--|    {N : Type u_5} [Semiring R] [DistribSMul N R] : DistribSMul N (AddMonoidAlgebra R M)

--| def MonoidAlgebra.singleAddHom.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    (m : M) : R →+ MonoidAlgebra R M
--|   `MonoidAlgebra.single` as an `AddMonoidHom`.
--|
--|   TODO: Rename to `singleAddMonoidHom`.
-- total

--| def AddMonoidAlgebra.singleAddHom.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    (m : M) : R →+ AddMonoidAlgebra R M
--|   `AddMonoidAlgebra.single` as an `AddMonoidHom`.
--|
--|   TODO: Rename to `singleAddMonoidHom`.
-- total

--| instance MonoidAlgebra.one.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] [One M] :
--|    One (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.zero.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] [Zero M] :
--|    One (AddMonoidAlgebra R M)

--| def AddMonoidAlgebra.mul'.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] [Add M]
--|    (x y : AddMonoidAlgebra R M) : AddMonoidAlgebra R M
--|   The multiplication in an additive monoid algebra.
--|
--|   We make it irreducible so that Lean doesn't unfold it when trying to unify two different
--|   things.
-- The (irreducible) multiplication of the `Mul` instance.
-- total

--| def MonoidAlgebra.mul'.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] [Mul M]
--|    (x y : MonoidAlgebra R M) : MonoidAlgebra R M
--|   The multiplication in a monoid algebra.
--|
--|   We make it irreducible so that Lean doesn't unfold it when trying to unify two different
--|   things.
-- The (irreducible) multiplication of the `Mul` instance.
-- total

--| instance MonoidAlgebra.instMul.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R] [Mul M] :
--|    Mul (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.instMul.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [Add M] : Mul (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonUnitalNonAssocSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] [Mul M] : NonUnitalNonAssocSemiring (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonUnitalNonAssocSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] [Add M] : NonUnitalNonAssocSemiring (AddMonoidAlgebra R M)

--| def MonoidAlgebra.ofMagma.{u_8, u_9} (R : Type u_8) (M : Type u_9) [Semiring R] [Mul M] :
--|    M →ₙ* MonoidAlgebra R M
--|   The embedding of a magma into its magma algebra.
-- total

--| instance AddMonoidAlgebra.nonUnitalSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] [AddSemigroup M] : NonUnitalSemiring (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonUnitalSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [Semigroup M] : NonUnitalSemiring (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonAssocSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] [AddZeroClass M] : NonAssocSemiring (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonAssocSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [MulOneClass M] : NonAssocSemiring (MonoidAlgebra R M)

--| def MonoidAlgebra.of.{u_8, u_9} (R : Type u_8) (M : Type u_9) [Semiring R]
--|    [MulOneClass M] : M →* MonoidAlgebra R M
--|   The embedding of a unital magma into its magma algebra.
-- total

--| def MonoidAlgebra.singleHom.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [MulOneClass M] : R × M →* MonoidAlgebra R M
--|   `MonoidAlgebra.single` as a `MonoidHom` from the product type into the monoid algebra.
--|
--|   Note the order of the elements of the product are reversed compared to the arguments of
--|   `MonoidAlgebra.single`.
-- total

--| def MonoidAlgebra.singleOneRingHom.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [MulOneClass M] : R →+* MonoidAlgebra R M
--|   `MonoidAlgebra.single 1` as a `RingHom`
-- total

--| def AddMonoidAlgebra.singleZeroRingHom.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Semiring R] [AddZeroClass M] : R →+* AddMonoidAlgebra R M
--|   `AddMonoidAlgebra.single 1` as a `RingHom`
-- total

--| instance AddMonoidAlgebra.semiring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [AddMonoid M] : Semiring (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.semiring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [Monoid M] : Semiring (MonoidAlgebra R M)

--| def MonoidAlgebra.uniqueRingEquiv.{u_1, u_4} {R : Type u_1} (M : Type u_4) [Semiring R]
--|    [Monoid M] [Subsingleton M] : MonoidAlgebra R M ≃+* R
--|   The trivial monoid algebra is the base ring.
-- total

--| def AddMonoidAlgebra.uniqueRingEquiv.{u_1, u_4} {R : Type u_1} (M : Type u_4) [Semiring R]
--|    [AddMonoid M] [Subsingleton M] : AddMonoidAlgebra R M ≃+* R
--|   The trivial additive monoid algebra is the base ring.
-- total

--| def MonoidAlgebra.curryAddEquiv.{u_1, u_4, u_5} {R : Type u_1} {M : Type u_4}
--|    {N : Type u_5} [Semiring R] [Monoid M] [Monoid N] :
--|    MonoidAlgebra R (M × N) ≃+ MonoidAlgebra (MonoidAlgebra R N) M
--|   A product monoid algebra is a nested monoid algebra.
-- total

--| def AddMonoidAlgebra.curryAddEquiv.{u_1, u_4, u_5} {R : Type u_1} {M : Type u_4}
--|    {N : Type u_5} [Semiring R] [AddMonoid M] [AddMonoid N] :
--|    AddMonoidAlgebra R (M × N) ≃+ AddMonoidAlgebra (AddMonoidAlgebra R N) M
--|   An additive product monoid algebra is a nested additive monoid algebra.
-- total

--| def MonoidAlgebra.curryRingEquiv.{u_1, u_4, u_5} {R : Type u_1} {M : Type u_4}
--|    {N : Type u_5} [Semiring R] [Monoid M] [Monoid N] :
--|    MonoidAlgebra R (M × N) ≃+* MonoidAlgebra (MonoidAlgebra R N) M
--|   A product monoid algebra is a nested monoid algebra.
-- total

--| def AddMonoidAlgebra.curryRingEquiv.{u_1, u_4, u_5} {R : Type u_1} {M : Type u_4}
--|    {N : Type u_5} [Semiring R] [AddMonoid M] [AddMonoid N] :
--|    AddMonoidAlgebra R (M × N) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R N) M
--|   An additive product monoid algebra is a nested additive monoid algebra.
-- total

--| instance MonoidAlgebra.nonUnitalCommSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [CommSemiring R] [CommSemigroup M] : NonUnitalCommSemiring (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonUnitalCommSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [CommSemiring R] [AddCommSemigroup M] : NonUnitalCommSemiring (AddMonoidAlgebra R M)

--| instance AddMonoidAlgebra.commSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [CommSemiring R] [AddCommMonoid M] : CommSemiring (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.commSemiring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [CommSemiring R]
--|    [CommMonoid M] : CommSemiring (MonoidAlgebra R M)

--| instance MonoidAlgebra.addCommGroup.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R] :
--|    AddCommGroup (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.addCommGroup.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R] :
--|    AddCommGroup (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonUnitalNonAssocRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R]
--|    [Mul M] : NonUnitalNonAssocRing (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonUnitalNonAssocRing.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [Ring R] [Add M] : NonUnitalNonAssocRing (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonUnitalRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R]
--|    [Semigroup M] : NonUnitalRing (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonUnitalRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R]
--|    [AddSemigroup M] : NonUnitalRing (AddMonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonAssocRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R]
--|    [AddZeroClass M] : NonAssocRing (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonAssocRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R]
--|    [MulOneClass M] : NonAssocRing (MonoidAlgebra R M)

--| instance MonoidAlgebra.ring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R] [Monoid M] :
--|    Ring (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.ring.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Ring R]
--|    [AddMonoid M] : Ring (AddMonoidAlgebra R M)

--| instance AddMonoidAlgebra.nonUnitalCommRing.{u_1, u_4} {R : Type u_1} {M : Type u_4}
--|    [CommRing R] [AddCommSemigroup M] : NonUnitalCommRing (AddMonoidAlgebra R M)

--| instance MonoidAlgebra.nonUnitalCommRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [CommRing R]
--|    [CommSemigroup M] : NonUnitalCommRing (MonoidAlgebra R M)

--| instance MonoidAlgebra.commRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [CommRing R]
--|    [CommMonoid M] : CommRing (MonoidAlgebra R M)

--| instance AddMonoidAlgebra.commRing.{u_1, u_4} {R : Type u_1} {M : Type u_4} [CommRing R]
--|    [AddCommMonoid M] : CommRing (AddMonoidAlgebra R M)

--| def AddMonoidAlgebra.ofMagma.{u_8, u_9} (R : Type u_8) (M : Type u_9) [Semiring R]
--|    [Add M] : Multiplicative M →ₙ* AddMonoidAlgebra R M
--|   The embedding of an additive magma into its additive magma algebra.
-- total

--| def AddMonoidAlgebra.of.{u_8, u_9} (R : Type u_8) (M : Type u_9) [Semiring R]
--|    [AddZeroClass M] : Multiplicative M →* AddMonoidAlgebra R M
--|   Embedding of a magma with zero into its magma algebra.
-- total

--| def AddMonoidAlgebra.of'.{u_8, u_9} (R : Type u_8) (M : Type u_9) [Semiring R] :
--|    M → AddMonoidAlgebra R M
--|   Embedding of a magma with zero `M`, into its magma algebra, having `M` as source.
-- total

--| def AddMonoidAlgebra.singleHom.{u_1, u_4} {R : Type u_1} {M : Type u_4} [Semiring R]
--|    [AddZeroClass M] : R × Multiplicative M →* AddMonoidAlgebra R M
--|   `Finsupp.single` as a `MonoidHom` from the product type into the additive monoid algebra.
--|
--|   Note the order of the elements of the product are reversed compared to the arguments of
--|   `Finsupp.single`.
-- total

/-! ## Tags of operations not declared in this module -/
