module

public import Mathlib.Algebra.Module.LinearMap.Index
import all Mathlib.Algebra.Module.LinearMap.Index
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.Matrix.Basis
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.Fin
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Algebra.Module.LinearMap.Index`

Mirror of `Mathlib.Algebra.Module.LinearMap.Index` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Algebra.Module.LinearMap.Index`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
