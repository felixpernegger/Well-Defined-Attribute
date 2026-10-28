import Mathlib.LinearAlgebra.Trace
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.MvPolynomial.Rename
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Div
import WellDefinedOldMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedOldMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

/-!
# Well-definedness tags for `Mathlib.LinearAlgebra.Trace`

Mirror of `Mathlib.LinearAlgebra.Trace` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.LinearAlgebra.Trace`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
