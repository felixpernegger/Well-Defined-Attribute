module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import all Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic`

Mirror of `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.Matrix.Charpoly.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.charmatrix.{u_1, u_4} {R : Type u_1} [CommRing R] {n : Type u_4}
--|    [DecidableEq n] [Fintype n] (M : Matrix n n R) : Matrix n n (Polynomial R)
--|   The "characteristic matrix" of `M : Matrix n n R` is the matrix of polynomials $t I - M$. The
--|   determinant of this matrix is the characteristic polynomial.
-- total

--| def Matrix.charpoly.{u_1, u_4} {R : Type u_1} [CommRing R] {n : Type u_4} [DecidableEq n]
--|    [Fintype n] (M : Matrix n n R) : Polynomial R
--|   The characteristic polynomial of a matrix `M` is given by $\det (t I - M)$.
-- `charpoly` of the empty matrix is `1`: the honest empty determinant.
-- total

/-! ## Tags of operations not declared in this module -/
