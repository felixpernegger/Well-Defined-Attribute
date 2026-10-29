module

public import Mathlib.Algebra.Polynomial.Basic
import all Mathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Algebra.Module.Submodule.Map
public import WellDefinedMathlib.Mathlib.Algebra.MonoidAlgebra.Defs
public import WellDefinedMathlib.Mathlib.Data.DFinsupp.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.Basic`

Mirror of `Mathlib.Algebra.Polynomial.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Polynomial.instZero.{u} {R : Type u} [Semiring R] : Zero (Polynomial R)

--| instance Polynomial.instOne.{u} {R : Type u} [Semiring R] : One (Polynomial R)

--| instance Polynomial.instAdd.{u} {R : Type u} [Semiring R] : Add (Polynomial R)

--| instance Polynomial.instNeg.{u} {R : Type u} [Ring R] : Neg (Polynomial R)

--| instance Polynomial.instSub.{u} {R : Type u} [Ring R] : Sub (Polynomial R)

--| instance Polynomial.instMul.{u} {R : Type u} [Semiring R] : Mul (Polynomial R)

--| instance Polynomial.instNSMul.{u} {R : Type u} [Semiring R] : SMul ℕ (Polynomial R)

--| instance Polynomial.smulZeroClass.{u, u_1} {R : Type u} [Semiring R] {S : Type u_1}
--|    [SMulZeroClass S R] : SMulZeroClass S (Polynomial R)

--| instance Polynomial.pow.{u} {R : Type u} [Semiring R] : Pow (Polynomial R) ℕ

--| instance Polynomial.instNatCast.{u} {R : Type u} [Semiring R] : NatCast (Polynomial R)

--| instance Polynomial.semiring.{u} {R : Type u} [Semiring R] : Semiring (Polynomial R)

--| instance Polynomial.distribSMul.{u, u_1} {R : Type u} [Semiring R] {S : Type u_1}
--|    [DistribSMul S R] : DistribSMul S (Polynomial R)

--| instance Polynomial.distribMulAction.{u, u_1} {R : Type u} [Semiring R] {S : Type u_1}
--|    [Monoid S] [DistribMulAction S R] : DistribMulAction S (Polynomial R)

--| instance Polynomial.module.{u, u_1} {R : Type u} [Semiring R] {S : Type u_1} [Semiring S]
--|    [Module S R] : Module S (Polynomial R)

--| instance Polynomial.unique.{u} {R : Type u} [Semiring R] [Subsingleton R] :
--|    Unique (Polynomial R)

--| def Polynomial.toFinsuppIso.{u} (R : Type u) [Semiring R] :
--|    Polynomial R ≃+* AddMonoidAlgebra R ℕ
--|   Ring isomorphism between `R[X]` and `R[ℕ]`. This is just an implementation detail, but it can
--|   be useful to transfer results from `Finsupp` to polynomials.
-- total

--| def Polynomial.toFinsuppIsoLinear.{u} (R : Type u) [Semiring R] :
--|    Polynomial R ≃ₗ[R] AddMonoidAlgebra R ℕ
--|   Linear isomorphism between `R[X]` and `R[ℕ]`. This is just an implementation detail, but it
--|   can be useful to transfer results from `Finsupp` to polynomials.
-- total

--| def Polynomial.support.{u} {R : Type u} [Semiring R] : Polynomial R → Finset ℕ
--|   The set of all `n` such that `X^n` has a non-zero coefficient.
-- total

--| def Polynomial.monomial.{u} {R : Type u} [Semiring R] (n : ℕ) : R →ₗ[R] Polynomial R
--|   `monomial s a` is the monomial `a * X^s`
-- total

--| def Polynomial.C.{u} {R : Type u} [Semiring R] : R →+* Polynomial R
--|   `C a` is the constant polynomial `a`. `C` is provided as a ring homomorphism.
-- total

--| def Polynomial.X.{u} {R : Type u} [Semiring R] : Polynomial R
--|   `X` is the polynomial variable (aka indeterminate).
-- total

--| def Polynomial.coeff.{u} {R : Type u} [Semiring R] : Polynomial R → ℕ →₀ R
--|   `coeff p n` (often denoted `p.coeff n`) is the coefficient of `X^n` in `p`.
-- total

--| def Polynomial.sum.{u, u_1} {R : Type u} [Semiring R] {S : Type u_1} [AddCommMonoid S]
--|    (p : Polynomial R) (f : ℕ → R → S) : S
--|   Summing the values of a function applied to the coefficients of a polynomial
-- total

--| def Polynomial.erase.{u_1} {R : Type u_1} [Semiring R] (n : ℕ) :
--|    Polynomial R → Polynomial R
--|   `erase p n` is the polynomial `p` in which the `X^n` term has been erased.
-- total

--| def Polynomial.update.{u} {R : Type u} [Semiring R] (p : Polynomial R) (n : ℕ) (a : R) :
--|    Polynomial R
--|   Replace the coefficient of a `p : R[X]` at a given degree `n : ℕ` by a given value `a : R`. If
--|   `a = 0`, this is equal to `p.erase n` If `p.natDegree < n` and `a ≠ 0`, this increases the
--|   degree to `n`.
-- total

--| def Polynomial.coeffs.{u} {R : Type u} [Semiring R] (p : Polynomial R) : Finset R
--|   The finset of nonzero coefficients of a polynomial.
-- total

--| instance Polynomial.commSemiring.{u} {R : Type u} [CommSemiring R] :
--|    CommSemiring (Polynomial R)

--| instance Polynomial.instZSMul.{u} {R : Type u} [Ring R] : SMul ℤ (Polynomial R)

--| instance Polynomial.instIntCast.{u} {R : Type u} [Ring R] : IntCast (Polynomial R)

--| instance Polynomial.ring.{u} {R : Type u} [Ring R] : Ring (Polynomial R)

--| instance Polynomial.commRing.{u} {R : Type u} [CommRing R] : CommRing (Polynomial R)

--| def Polynomial.ofMultiset.{u} {R : Type u} [CommRing R] :
--|    AddChar (Multiset R) (Polynomial R)
--|   The map sending a collection of roots into a polynomial, as a morphism.
-- total

/-! ## Tags of operations not declared in this module -/
