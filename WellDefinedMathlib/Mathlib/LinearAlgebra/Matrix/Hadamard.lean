module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
import all Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Hadamard`

Mirror of `Mathlib.LinearAlgebra.Matrix.Hadamard` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Matrix.Hadamard`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.hadamard.{u_1, u_2, u_3} {α : Type u_1} {m : Type u_2} {n : Type u_3} [Mul α]
--|    (A B : Matrix m n α) : Matrix m n α
--|   `Matrix.hadamard` (denoted as `⊙` within the Matrix namespace) defines the Hadamard product,
--|   which is the pointwise product of two matrices of the same size.
-- total

/-! ## Tags of operations not declared in this module -/
