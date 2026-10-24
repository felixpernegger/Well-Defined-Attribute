import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finset.Sort
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.Data.Matrix.Mul
import WellDefinedMathlib.Mathlib.Data.Sym.Sym2
import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`

Mirror of `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.LinearAlgebra.Matrix.Determinant.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Matrix.detRowAlternating.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n]
--|    {R : Type v} [CommRing R] : (n → R) [⋀^n]→ₗ[R] R
--|   `det` is an `AlternatingMap` in the rows of the matrix.
-- total

--| def Matrix.det.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n] {R : Type v}
--|    [CommRing R] (M : Matrix n n R) : R
--|   The determinant of a matrix given by the Leibniz formula.
-- `det` of the empty matrix is `1` (the empty product); `0` for dependent columns is a theorem.
-- total

--| def Matrix.detMonoidHom.{v, u_2} {n : Type u_2} [DecidableEq n] [Fintype n] {R : Type v}
--|    [CommRing R] : Matrix n n R →* R
--|   The determinant of a matrix, as a monoid homomorphism.
-- total

/-! ## Tags of operations not declared in this module -/
