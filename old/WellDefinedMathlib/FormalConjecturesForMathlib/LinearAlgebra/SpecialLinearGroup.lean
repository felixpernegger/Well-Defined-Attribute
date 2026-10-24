import FormalConjecturesForMathlib.LinearAlgebra.SpecialLinearGroup
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Trace
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.LinearAlgebra.SpecialLinearGroup`

Mirror of `FormalConjecturesForMathlib.LinearAlgebra.SpecialLinearGroup` (see
`old/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.LinearAlgebra.SpecialLinearGroup`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Matrix.SpecialLinearGroup.diagonalSubgroup.{u_1, u_2} (n : Type u_1) [DecidableEq n]
--|    [Fintype n] (R : Type u_2) [CommRing R] : Subgroup (Matrix.SpecialLinearGroup n R)
--|   The group of invertible diagonal matrices with determinant 1.
-- total

/-! ## Tags of operations not declared in this module -/
