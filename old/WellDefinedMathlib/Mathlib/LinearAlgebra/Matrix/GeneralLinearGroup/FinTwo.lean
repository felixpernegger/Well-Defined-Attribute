import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo`

Mirror of `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo` (see `old/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Matrix.IsParabolic.{u_1} {R : Type u_1} [CommRing R] (m : Matrix (Fin 2) (Fin 2) R) :
--|    Prop
--|   A `2 × 2` matrix is *parabolic* if it is non-scalar and its discriminant is 0.
-- total

--| def Matrix.parabolicEigenvalue.{u_1} {K : Type u_1} [Field K]
--|    (m : Matrix (Fin 2) (Fin 2) K) : K
--|   The unique eigenvalue of a parabolic matrix (junk if `m` is not parabolic).
-- `(2 : K) ≠ 0` is added: in characteristic 2, `trace / 2 = 0` is not the eigenvalue (all lemmas
-- assume `NeZero (2 : K)`).
declare_well_defined {K : Type*} [Field K] (m : Matrix (Fin 2) (Fin 2) K) :
    m.parabolicEigenvalue if [m.IsParabolic, (2 : K) ≠ 0]

--| def Matrix.IsHyperbolic.{u_1} {R : Type u_1} [CommRing R] [Preorder R]
--|    (m : Matrix (Fin 2) (Fin 2) R) : Prop
--|   A `2 × 2` matrix is *hyperbolic* if its discriminant is strictly positive.
-- total

--| def Matrix.IsElliptic.{u_1} {R : Type u_1} [CommRing R] [Preorder R]
--|    (m : Matrix (Fin 2) (Fin 2) R) : Prop
--|   A `2 × 2` matrix is *elliptic* if its discriminant is strictly negative.
-- total

--| def Matrix.GeneralLinearGroup.upperRightHom.{u_1} {R : Type u_1} [Ring R] :
--|    AddChar R (GL (Fin 2) R)
--|   The map sending `x` to `[1, x; 0, 1]` (bundled as an `AddChar`).
-- total

--| abbrev Matrix.GeneralLinearGroup.IsParabolic.{u_1} {R : Type u_1} [CommRing R]
--|    (g : GL (Fin 2) R) : Prop
--|   Synonym of `Matrix.IsParabolic`, for dot-notation.
-- total

--| abbrev Matrix.GeneralLinearGroup.IsElliptic.{u_1} {R : Type u_1} [CommRing R] [Preorder R]
--|    (g : GL (Fin 2) R) : Prop
--|   Synonym of `Matrix.IsElliptic`, for dot-notation.
-- total

--| abbrev Matrix.GeneralLinearGroup.IsHyperbolic.{u_1} {R : Type u_1} [CommRing R] [Preorder R]
--|    (g : GL (Fin 2) R) : Prop
--|   Synonym of `Matrix.IsHyperbolic`, for dot-notation.
-- total

--| def Matrix.GeneralLinearGroup.fixpointPolynomial.{u_1} {R : Type u_1} [CommRing R]
--|    (g : GL (Fin 2) R) : Polynomial R
--|   Polynomial whose roots are the fixed points of `g` considered as a Möbius transformation.
--|
--|   See `Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff`.
-- total

/-! ## Tags of operations not declared in this module -/
