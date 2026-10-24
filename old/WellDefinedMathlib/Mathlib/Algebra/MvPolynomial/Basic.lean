import Mathlib.Algebra.MvPolynomial.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat

/-!
# Well-definedness tags for `Mathlib.Algebra.MvPolynomial.Basic`

Mirror of `Mathlib.Algebra.MvPolynomial.Basic` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.MvPolynomial.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev MvPolynomial.{u_1, u_2} (σ : Type u_1) (R : Type u_2) [CommSemiring R] :
--|    Type (max u_2 u_1)
--|   Multivariate polynomial, where `σ` is the index set of the variables and `R` is the
--|   coefficient ring
-- total

--| def MvPolynomial.monomial.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R]
--|    (s : σ →₀ ℕ) : R →ₗ[R] MvPolynomial σ R
--|   `monomial s a` is the monomial with coefficient `a` and exponents given by `s`
-- total

--| def MvPolynomial.C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] :
--|    R →+* MvPolynomial σ R
--|   `C a` is the constant polynomial with value `a`
-- total

--| def MvPolynomial.X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (n : σ) :
--|    MvPolynomial σ R
--|   `X n` is the degree `1` monomial $X_n$.
-- total

--| def MvPolynomial.monomialOneHom.{u, u_1} (R : Type u) (σ : Type u_1) [CommSemiring R] :
--|    Multiplicative (σ →₀ ℕ) →* MvPolynomial σ R
--|   `fun s ↦ monomial s 1` as a homomorphism.
-- total

--| def MvPolynomial.support.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R]
--|    (p : MvPolynomial σ R) : Finset (σ →₀ ℕ)
--|   The finite set of all `m : σ →₀ ℕ` such that `X^m` has a non-zero coefficient.
-- total

--| def MvPolynomial.coeffAddMonoidHom.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R]
--|    (m : σ →₀ ℕ) : MvPolynomial σ R →+ R
--|   `AddMonoidAlgebra.coeff · m` but promoted to an `AddMonoidHom`.
-- total

--| def MvPolynomial.lcoeff.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R]
--|    (m : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] R
--|   `AddMonoidAlgebra.coeff · m` but promoted to a `LinearMap`.
-- total

--| def MvPolynomial.coeffs.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R]
--|    (p : MvPolynomial σ R) : Finset R
--|   The finset of nonzero coefficients of a multivariate polynomial.
-- `coeffs 0 = ∅`: the zero polynomial has no nonzero coefficients.
-- total

--| def MvPolynomial.constantCoeff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] :
--|    MvPolynomial σ R →+* R
--|   `constantCoeff p` returns the constant term of the polynomial `p`, defined as `coeff 0 p`.
--|   This is a ring homomorphism.
-- total

--| def MvPolynomial.coeffsIn.{u_2, u_3, u_4} {R : Type u_2} {S : Type u_3} (σ : Type u_4)
--|    [CommSemiring R] [CommSemiring S] [Module R S] (M : Submodule R S) :
--|    Submodule R (MvPolynomial σ S)
--|   The `R`-submodule of multivariate polynomials whose coefficients lie in an `R`-submodule `M`.
-- total

--| def MvPolynomial.mvPolynomialInferBaseImpl : Mathlib.Tactic.Polynomial.PolynomialExt
--|   Infer base ring for `MvPolynomial _ R`. Used by the `polynomial` tactic.
-- skip: meta definition for the `polynomial` tactic

/-! ## Tags of operations not declared in this module -/
