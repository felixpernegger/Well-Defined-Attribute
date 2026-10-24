import Mathlib.RingTheory.Polynomial.Bernstein
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Basic
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Polynomial.Bernstein`

Mirror of `Mathlib.RingTheory.Polynomial.Bernstein` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Polynomial.Bernstein`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def bernsteinPolynomial.{u_1} (R : Type u_1) [CommRing R] (n ν : ℕ) : Polynomial R
--|   `bernsteinPolynomial R n ν` is `(choose n ν) * X^ν * (1 - X)^(n - ν)`.
--|
--|   Although the coefficients are integers, it is convenient to work over an arbitrary commutative
--|   ring.
-- `0` for `n < ν`, as `choose n ν = 0`: the documented formula and the standard
-- extension (compatible with the recursion in `n`).
-- total

/-! ## Tags of operations not declared in this module -/
