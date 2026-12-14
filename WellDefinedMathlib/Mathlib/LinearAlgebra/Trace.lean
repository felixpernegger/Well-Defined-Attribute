module

public import Mathlib.LinearAlgebra.Trace
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Trace`

The tags that can first be stated in `Mathlib.LinearAlgebra.Trace` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def LinearMap.trace.{u, v} (R : Type u) [CommSemiring R] (M : Type v) [AddCommMonoid M]
--|    [Module R M] : (M →ₗ[R] M) →ₗ[R] R
--|   Trace of an endomorphism independent of basis.
-- Undocumented `0` if `M` has no finite basis (also for finite projective modules, which do
-- have a trace).
declare_well_defined (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) :
  LinearMap.trace R M f if [Module.Free R M, Module.Finite R M]

/-! ## Tags of operations not declared in this module -/
