module

public import Mathlib.Algebra.Module.LinearMap.Index
import all Mathlib.Algebra.Module.LinearMap.Index
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.Algebra.Module.LinearMap.Index`

The tags that can first be stated in `Mathlib.Algebra.Module.LinearMap.Index` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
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
