module

public import Mathlib.LinearAlgebra.Trace
import all Mathlib.LinearAlgebra.Trace
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Rename
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Div
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Trace`

Mirror of `Mathlib.LinearAlgebra.Trace` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Trace`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LinearMap.traceAux.{u, v, w} (R : Type u) [CommSemiring R] {M : Type v}
--|    [AddCommMonoid M] [Module R M] {ι : Type w} [DecidableEq ι] [Fintype ι]
--|    (b : Module.Basis ι R M) : (M →ₗ[R] M) →ₗ[R] R
--|   The trace of an endomorphism given a basis.
-- The trace computed in a given finite basis.
-- total

--| def LinearMap.trace.{u, v} (R : Type u) [CommSemiring R] (M : Type v) [AddCommMonoid M]
--|    [Module R M] : (M →ₗ[R] M) →ₗ[R] R
--|   Trace of an endomorphism independent of basis.
-- Undocumented `0` if `M` has no finite basis (also for finite projective modules, which do
-- have a trace).
declare_well_defined (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) :
  LinearMap.trace R M f if [Module.Free R M, Module.Finite R M]

/-! ## Tags of operations not declared in this module -/
