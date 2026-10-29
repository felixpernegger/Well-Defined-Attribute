module

public import Mathlib.LinearAlgebra.Matrix.Permanent
import all Mathlib.LinearAlgebra.Matrix.Permanent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Permanent`

Mirror of `Mathlib.LinearAlgebra.Matrix.Permanent` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Matrix.Permanent`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.permanent.{u_1, u_2} {n : Type u_1} [DecidableEq n] [Fintype n] {R : Type u_2}
--|    [CommSemiring R] (M : Matrix n n R) : R
--|   The permanent of a square matrix defined as a sum over all permutations. This is analogous to
--|   the determinant but without alternating signs.
-- The permanent of the empty matrix is `1`, the empty product (as `det`).
-- total

/-! ## Tags of operations not declared in this module -/
