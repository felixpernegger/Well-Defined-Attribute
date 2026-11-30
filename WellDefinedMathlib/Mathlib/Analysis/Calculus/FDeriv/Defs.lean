module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import all Mathlib.Analysis.Calculus.FDeriv.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.FDeriv.Defs`

Mirror of `Mathlib.Analysis.Calculus.FDeriv.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Calculus.FDeriv.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HasFDerivWithinAt.{u_1, u_2, u_3} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (f' : E →L[𝕜] F)
--|    (s : Set E) (x : E) : Prop
--|   A function `f` has the continuous linear map `f'` as derivative at `x` within a set `s` if `f
--|   x' = f x + f' (x' - x) + o (x' - x)` when `x'` tends to `x` inside `s`.
-- total

--| def HasFDerivAt.{u_1, u_2, u_3} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2}
--|    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3} [AddCommGroup F]
--|    [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (f' : E →L[𝕜] F) (x : E) : Prop
--|   A function `f` has the continuous linear map `f'` as derivative at `x` if `f x' = f x + f' (x'
--|   - x) + o (x' - x)` when `x'` tends to `x`.
-- total

--| def HasStrictFDerivAt.{u_1, u_2, u_3} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (f' : E →L[𝕜] F)
--|    (x : E) : Prop
--|   A function `f` has derivative `f'` at `a` in the sense of *strict differentiability* if `f x -
--|   f y - f' (x - y) = o(x - y)` as `x, y → a`. This form of differentiability is required, e.g.,
--|   by the inverse function theorem. Any `C^1` function on a vector space over `ℝ` is strictly
--|   differentiable but this definition works, e.g., for vector spaces over `p`-adic numbers.
-- total

--| def DifferentiableWithinAt.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (s : Set E) (x : E) :
--|    Prop
--|   A function `f` is differentiable at a point `x` within a set `s` if it admits a derivative
--|   there (possibly non-unique).
-- total

--| def DifferentiableAt.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (x : E) : Prop
--|   A function `f` is differentiable at a point `x` if it admits a derivative there (possibly non-
--|   unique).
-- total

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

--| def DifferentiableOn.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) (s : Set E) : Prop
--|   `DifferentiableOn 𝕜 f s` means that `f` is differentiable within `s` at any point of `s`.
-- total

--| def Differentiable.{u_1, u_2, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {F : Type u_3}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E → F) : Prop
--|   `Differentiable 𝕜 f` means that `f` is differentiable at any point.
-- total

/-! ## Tags of operations not declared in this module -/
