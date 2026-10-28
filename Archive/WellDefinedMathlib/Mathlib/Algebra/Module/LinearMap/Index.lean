import Mathlib.Algebra.Module.LinearMap.Index
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Algebra.Module.LinearMap.Index`

Mirror of `Mathlib.Algebra.Module.LinearMap.Index` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Module.LinearMap.Index`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def LinearMap.index.{u_1, u_2, u_3} {M : Type u_1} {N : Type u_2} [AddCommGroup M]
--|    [AddCommGroup N] {R : Type u_3} [Ring R] [Module R M] [Module R N] (f : M →ₗ[R] N) :
--|    ℤ
--|   The index of a linear map with sign convention `index = dim ker - dim coker`.
--|
--|   In the case that either the kernel or cokernel has infinite rank, the value is junk.
declare_well_defined {M N : Type*} [AddCommGroup M] [AddCommGroup N] {R : Type*} [Ring R]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    f.index if [Module.rank R (LinearMap.ker f) < Cardinal.aleph0,
      Module.rank R (N ⧸ LinearMap.range f) < Cardinal.aleph0]

/-! ## Tags of operations not declared in this module -/
