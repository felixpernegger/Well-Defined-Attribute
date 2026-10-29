module

public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import all Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.SemiringInverse`

Mirror of `Mathlib.LinearAlgebra.Matrix.SemiringInverse` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.Matrix.SemiringInverse`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.detp.{u_1, u_3} {n : Type u_1} {R : Type u_3} [Fintype n] [DecidableEq n]
--|    [CommSemiring R] (s : ℤˣ) (A : Matrix n n R) : R
--|   The determinant, but only the terms of a given sign. `A.detp 1` is written `|A|⁺` in the
--|   literature and `A.detp (-1)` is written `|A|⁻`.
-- The sum over permutations of sign `s`; for the empty matrix the identity permutation gives
-- `detp 1 = 1` and `detp (-1) = 0`, which is honest.
-- total

--| def Matrix.IsDetpBalanced.{u_1, u_3} {n : Type u_1} {R : Type u_3} [Fintype n]
--|    [DecidableEq n] [CommSemiring R] (A : Matrix n n R) (a b : R) : Prop
--|   A square matrix `A` over a commutative semiring `R` is "determinant balanced" with respect to
--|   `a b : R` if `a|A|⁺ + b|A|⁻ = b|A|⁺ + a|A|⁻`. Over a commutative ring, this is equivalent to
--|   `(a - b)|A| = 0`, see `Matrix.isDetpBalanced_iff_sub_mul_det_eq_zero`.
-- total

--| def Matrix.Nonsingular.{u_1, u_3} {n : Type u_1} {R : Type u_3} [Fintype n]
--|    [DecidableEq n] [CommSemiring R] (A : Matrix n n R) : Prop
--|   A square matrix `A` over a commutative semiring `R` is called nonsingular if it is only
--|   determinant balanced with respect to equal elements.
--|
--|   See also See also `Matrix.Nondegenerate`.
-- total

--| def Matrix.adjp.{u_1, u_3} {n : Type u_1} {R : Type u_3} [Fintype n] [DecidableEq n]
--|    [CommSemiring R] (s : ℤˣ) (A : Matrix n n R) : Matrix n n R
--|   The adjugate matrix, but only the terms of a given sign.
-- total

/-! ## Tags of operations not declared in this module -/
