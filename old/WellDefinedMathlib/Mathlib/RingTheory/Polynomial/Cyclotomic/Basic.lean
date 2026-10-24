import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Complex.Log
import WellDefinedMathlib.Mathlib.CategoryTheory.Functor.Basic
import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.NumberTheory.ArithmeticFunction.Moebius
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`

Mirror of `Mathlib.RingTheory.Polynomial.Cyclotomic.Basic` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.Polynomial.Cyclotomic.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Polynomial.cyclotomic'.{u_2} (n : ℕ) (R : Type u_2) [CommRing R] [IsDomain R] :
--|    Polynomial R
--|   The modified `n`-th cyclotomic polynomial with coefficients in `R`, it is the usual cyclotomic
--|   polynomial if there is a primitive `n`-th root of unity in `R`.
-- The product over the primitive roots in `R`, as documented ("modified"); `1` for
-- `n = 0` is the empty product.
-- total

--| def Polynomial.cyclotomic.{u_1} (n : ℕ) (R : Type u_1) [Ring R] : Polynomial R
--|   The `n`-th cyclotomic polynomial with coefficients in `R`.
-- Questionable: `cyclotomic 0 R = 1` is a separate case of the definition, undocumented;
-- `∏ d ∈ n.divisors, cyclotomic d R = X ^ n - 1` fails for `n = 0`.
declare_well_defined (n : ℕ) (R : Type*) [Ring R] : Polynomial.cyclotomic n R if n ≠ 0

/-! ## Tags of operations not declared in this module -/
