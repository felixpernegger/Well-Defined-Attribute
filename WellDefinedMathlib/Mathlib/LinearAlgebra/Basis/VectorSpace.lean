module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.LinearAlgebra.LinearPMap

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Basis.VectorSpace`

The tags that can first be stated in `Mathlib.LinearAlgebra.Basis.VectorSpace` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def LinearMap.leftInverse.{u_3, u_4, u_5} {K : Type u_3} {V : Type u_4} {V' : Type u_5}
--|    [DivisionRing K] [AddCommGroup V] [AddCommGroup V'] [Module K V] [Module K V']
--|    (f : V →ₗ[K] V') : V' →ₗ[K] V
--|   The left inverse of `f : E →ₗ[𝕜] F`.
--|
--|   If `f` is not injective, then we use the junk value `0`.
declare_well_defined {K V V' : Type*} [DivisionRing K] [AddCommGroup V] [AddCommGroup V']
    [Module K V] [Module K V'] (f : V →ₗ[K] V') :
    f.leftInverse if Function.Injective f

/-! ## Tags of operations not declared in this module -/
