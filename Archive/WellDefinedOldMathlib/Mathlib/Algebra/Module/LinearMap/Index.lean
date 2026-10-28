import Mathlib.Algebra.Module.LinearMap.Index
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.GCDMonoid.Finset
import WellDefinedOldMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
import WellDefinedOldMathlib.Mathlib.Data.Matrix.Basis
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Basis.Fin
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedOldMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Aleph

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
