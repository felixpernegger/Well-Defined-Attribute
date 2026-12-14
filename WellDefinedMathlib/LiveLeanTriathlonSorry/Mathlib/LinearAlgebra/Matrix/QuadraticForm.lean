module

public import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm`

The tags that can first be stated in
`LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Matrix.TakesValue {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
--|    Prop
--|   A quadratic form, represented as a matrix, takes a particular value for some integer vector
--|   input
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
  M.TakesValue m if []

--| def Matrix.Universal {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop
--|   A quadratic form, represented as a matrix, is universal if it takes every positive integer
--|   value.
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
  M.Universal if []

--| def Matrix.Integral {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop
--|   A quadratic form is integral if it takes only integer values on integer vectors.
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
  M.Integral if []

/-! ## Tags of operations not declared in this module -/
