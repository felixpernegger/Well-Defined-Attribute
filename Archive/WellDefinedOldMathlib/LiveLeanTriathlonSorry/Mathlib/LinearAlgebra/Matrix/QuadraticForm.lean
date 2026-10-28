import LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Matrix.Mul

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm`

Mirror of `LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.LinearAlgebra.Matrix.QuadraticForm`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Matrix.TakesValue {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
--|    Prop
--|   A quadratic form, represented as a matrix, takes a particular value for some integer vector
--|   input
declare_well_defined {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
  M.TakesValue m for body
well_defined_iff {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
  M.TakesValue m if []

--| def Matrix.Universal {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop
--|   A quadratic form, represented as a matrix, is universal if it takes every positive integer
--|   value.
declare_well_defined {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
  M.Universal for body
well_defined_iff {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : M.Universal if []

--| def Matrix.Integral {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop
--|   A quadratic form is integral if it takes only integer values on integer vectors.
declare_well_defined {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
  M.Integral for body
well_defined_iff {R : Type} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : M.Integral if []

/-! ## Tags of operations not declared in this module -/
