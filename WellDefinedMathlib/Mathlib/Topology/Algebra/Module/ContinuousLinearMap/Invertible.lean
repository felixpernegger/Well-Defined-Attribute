module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`

Mirror of `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
