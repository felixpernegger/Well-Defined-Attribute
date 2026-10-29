module

public import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm
import all LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Matrix.Mul

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm`

Mirror of `LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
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
