module

public import Mathlib.LinearAlgebra.Matrix.Trace
import all Mathlib.LinearAlgebra.Matrix.Trace
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Matrix.Trace`

Mirror of `Mathlib.LinearAlgebra.Matrix.Trace` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Matrix.Trace`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Matrix.trace.{u_3, u_6} {n : Type u_3} {R : Type u_6} [Fintype n] [AddCommMonoid R]
--|    (A : Matrix n n R) : R
--|   The trace of a square matrix. For more bundled versions, see:
--|   * `Matrix.traceAddMonoidHom`
--|   * `Matrix.traceLinearMap`
-- total

--| def Matrix.traceAddMonoidHom.{u_3, u_6} (n : Type u_3) (R : Type u_6) [Fintype n]
--|    [AddCommMonoid R] : Matrix n n R →+ R
--|   `Matrix.trace` as an `AddMonoidHom`
-- total

--| def Matrix.traceLinearMap.{u_3, u_5, u_6} (n : Type u_3) (α : Type u_5) (R : Type u_6)
--|    [Fintype n] [AddCommMonoid R] [Semiring α] [Module α R] : Matrix n n R →ₗ[α] R
--|   `Matrix.trace` as a `LinearMap`
-- total

/-! ## Tags of operations not declared in this module -/
