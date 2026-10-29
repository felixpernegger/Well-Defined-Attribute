module

public import Mathlib.RingTheory.PowerSeries.Basic
import all Mathlib.RingTheory.PowerSeries.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.Basic`

Mirror of `Mathlib.RingTheory.PowerSeries.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.PowerSeries.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev PowerSeries.{u_1} (R : Type u_1) : Type u_1
--|   Formal power series over a coefficient type `R`
-- total

--| def PowerSeries.coeff.{u_1} {R : Type u_1} [Semiring R] (n : ℕ) : PowerSeries R →ₗ[R] R
--|   The `n`th coefficient of a formal power series.
-- total

--| def PowerSeries.monomial.{u_1} {R : Type u_1} [Semiring R] (n : ℕ) : R →ₗ[R] PowerSeries R
--|   The `n`th monomial with coefficient `a` as formal power series.
-- total

--| def PowerSeries.mk.{u_2} {R : Type u_2} (f : ℕ → R) : PowerSeries R
--|   Constructor for formal power series.
-- total

--| def PowerSeries.constantCoeff.{u_1} {R : Type u_1} [Semiring R] : PowerSeries R →+* R
--|   The constant coefficient of a formal power series.
-- total

--| def PowerSeries.C.{u_1} {R : Type u_1} [Semiring R] : R →+* PowerSeries R
--|   The constant formal power series.
-- total

--| def PowerSeries.X.{u_1} {R : Type u_1} [Semiring R] : PowerSeries R
--|   The variable of the formal power series ring.
-- total

--| def PowerSeries.map.{u_1, u_2} {R : Type u_1} [Semiring R] {S : Type u_2} [Semiring S]
--|    (f : R →+* S) : PowerSeries R →+* PowerSeries S
--|   The map between formal power series induced by a map on the coefficients.
-- total

--| def PowerSeries.toSubring.{u_1} {R : Type u_1} [Ring R] (p : PowerSeries R)
--|    (T : Subring R) (hp : ∀ (n : ℕ), (PowerSeries.coeff n) p ∈ T) : PowerSeries ↥T
--|   Given a formal power series `p` and a subring `T` that contains the coefficients of `p`,
--|   return the corresponding formal power series whose coefficients are in `T`.
-- total

--| def PowerSeries.rescale.{u_1} {R : Type u_1} [CommSemiring R] (a : R) :
--|    PowerSeries R →+* PowerSeries R
--|   The ring homomorphism taking a power series `f(X)` to `f(aX)`.
-- total

--| def PowerSeries.evalNegHom.{u_2} {A : Type u_2} [CommRing A] :
--|    PowerSeries A →+* PowerSeries A
--|   The ring homomorphism taking a power series `f(X)` to `f(-X)`.
-- total

--| def PowerSeries.mapAlgHom.{u_1, u_2, u_3} {R : Type u_1} {A : Type u_2} {B : Type u_3}
--|    [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
--|    (φ : A →ₐ[R] B) : PowerSeries A →ₐ[R] PowerSeries B
--|   Change of coefficients in power series, as an `AlgHom`
-- total

--| def Polynomial.toPowerSeries.{u_1} {R : Type u_1} [Semiring R] :
--|    Polynomial R → PowerSeries R
--|   The natural inclusion from polynomials into formal power series.
-- total

--| instance Polynomial.coeToPowerSeries.{u_1} {R : Type u_1} [Semiring R] :
--|    Coe (Polynomial R) (PowerSeries R)

--| def Polynomial.coeToPowerSeries.ringHom.{u_1} {R : Type u_1} [Semiring R] :
--|    Polynomial R →+* PowerSeries R
--|   The coercion from polynomials to power series as a ring homomorphism.
-- total

--| def Polynomial.coeToPowerSeries.algHom.{u_1, u_2} {R : Type u_1} [CommSemiring R]
--|    (A : Type u_2) [Semiring A] [Algebra R A] : Polynomial R →ₐ[R] PowerSeries A
--|   The coercion from polynomials to power series as an algebra homomorphism.
-- total

--| instance PowerSeries.algebraPolynomial.{u_1, u_2} {R : Type u_1} {A : Type u_2}
--|    [CommSemiring R] [CommSemiring A] [Algebra R A] :
--|    Algebra (Polynomial R) (PowerSeries A)

--| instance PowerSeries.algebraPowerSeries.{u_1, u_2} {R : Type u_1} {A : Type u_2}
--|    [CommSemiring R] [CommSemiring A] [Algebra R A] :
--|    Algebra (PowerSeries R) (PowerSeries A)

--| instance PowerSeries.algebraPolynomial'.{u_1, u_3} {R : Type u_1} [CommSemiring R]
--|    {A : Type u_3} [CommSemiring A] [Algebra R (Polynomial A)] :
--|    Algebra R (PowerSeries A)

/-! ## Tags of operations not declared in this module -/
