module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import all Mathlib.Analysis.Calculus.FDeriv.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.FDeriv.Defs`

The tags that can first be stated in `Mathlib.Analysis.Calculus.FDeriv.Defs` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def fderivWithin.{u_4, u_5, u_6} (𝕜 : Type u_4) [NontriviallyNormedField 𝕜] {E : Type u_5}
--|    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_6} [AddCommGroup F]
--|    [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (s : Set E) (x : E) : E →L[𝕜] F
--|   If `f` has a derivative at `x` within `s`, then `fderivWithin 𝕜 f s x` is such a derivative.
--|   Otherwise, it is set to `0`. We also set it to be zero, if zero is one of possible
--|   derivatives.
-- Questionable: only the documented non-differentiable junk, as for `derivWithin`; no
-- `UniqueDiffWithinAt 𝕜 s x`, although the docstring also picks `0` among several derivatives.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (f : E → F) (s : Set E) (x : E) :
  fderivWithin 𝕜 f s x if DifferentiableWithinAt 𝕜 f s x

--| def fderiv.{u_4, u_5, u_6} (𝕜 : Type u_4) [NontriviallyNormedField 𝕜] {E : Type u_5}
--|    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_6} [AddCommGroup F]
--|    [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (x : E) : E →L[𝕜] F
--|   If `f` has a derivative at `x`, then `fderiv 𝕜 f x` is such a derivative. Otherwise, it is set
--|   to `0`.
-- As `deriv`: `0` if `f` is not differentiable at `x`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (f : E → F) (x : E) :
  fderiv 𝕜 f x if DifferentiableAt 𝕜 f x by
  -- `fderiv` is `fderivWithin` on `univ` (Mathlib v4.36.0).
  obtain ⟨f', hf⟩ := h_wd
  exact ⟨f', by unfold HasFDerivWithinAt; rwa [nhdsWithin_univ]⟩

/-! ## Tags of operations not declared in this module -/
