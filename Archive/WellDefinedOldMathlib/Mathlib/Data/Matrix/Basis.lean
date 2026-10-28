import Mathlib.Data.Matrix.Basis
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Matrix.Mul
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Matrix.Basis`

Mirror of `Mathlib.Data.Matrix.Basis` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Matrix.Basis`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Matrix.single.{u_2, u_3, u_7} {m : Type u_2} {n : Type u_3} {α : Type u_7}
--|    [DecidableEq m] [DecidableEq n] [Zero α] (i : m) (j : n) (a : α) : Matrix m n α
--|   `single i j a` is the matrix with `a` in the `i`-th row, `j`-th column, and zeroes elsewhere.
-- `c` at `(i, j)` and `0` elsewhere: this is the definition, not junk.
-- total

--| def Matrix.singleAddMonoidHom.{u_2, u_3, u_7} {m : Type u_2} {n : Type u_3} {α : Type u_7}
--|    [DecidableEq m] [DecidableEq n] [AddCommMonoid α] (i : m) (j : n) :
--|    α →+ Matrix m n α
--|   `Matrix.single` as a bundled additive map.
-- total

--| def Matrix.singleLinearMap.{u_2, u_3, u_5, u_7} {m : Type u_2} {n : Type u_3}
--|    (R : Type u_5) {α : Type u_7} [DecidableEq m] [DecidableEq n] [Semiring R]
--|    [AddCommMonoid α] [Module R α] (i : m) (j : n) : α →ₗ[R] Matrix m n α
--|   `Matrix.single` as a bundled linear map.
-- total

--| def Matrix.liftLinear.{u_2, u_3, u_5, u_6, u_7, u_8} {m : Type u_2} {n : Type u_3}
--|    {R : Type u_5} (S : Type u_6) {α : Type u_7} {β : Type u_8} [DecidableEq m]
--|    [DecidableEq n] [Fintype m] [Fintype n] [Semiring R] [Semiring S] [AddCommMonoid α]
--|    [AddCommMonoid β] [Module R α] [Module R β] [Module S β] [SMulCommClass R S β] :
--|    (m → n → α →ₗ[R] β) ≃ₗ[S] Matrix m n α →ₗ[R] β
--|   Families of linear maps acting on each element are equivalent to linear maps from a matrix.
--|
--|   This can be thought of as the matrix version of `LinearMap.lsum`.
-- total

/-! ## Tags of operations not declared in this module -/
