import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedOldMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`

Mirror of `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ContinuousLinearMap.IsInvertible.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2}
--|    {M₂ : Type u_3} [TopologicalSpace M] [TopologicalSpace M₂] [Semiring R]
--|    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂] (f : M →L[R] M₂) :
--|    Prop
--|   A continuous linear map is invertible if it is the forward direction of a continuous linear
--|   equivalence.
-- total

--| def ContinuousLinearMap.inverse.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2}
--|    {M₂ : Type u_3} [TopologicalSpace M] [TopologicalSpace M₂] [Semiring R]
--|    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂] :
--|    (M →L[R] M₂) → M₂ →L[R] M
--|   Introduce a function `inverse` from `M →L[R] M₂` to `M₂ →L[R] M`, which sends `f` to `f.symm`
--|   if `f` is a continuous linear equivalence and to `0` otherwise.  This definition is somewhat
--|   ad hoc, but one needs a fully (rather than partially) defined inverse function for some
--|   purposes, including for calculus.
-- Questionable: the docstring documents `0` for non-invertible `f` ("somewhat ad
-- hoc"), as `Ring.inverse` (`inverse_of_not_isInvertible`).
declare_well_defined {R M M₂ : Type*} [TopologicalSpace M] [TopologicalSpace M₂] [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂] (f : M →L[R] M₂) :
  ContinuousLinearMap.inverse f if f.IsInvertible

/-! ## Tags of operations not declared in this module -/
