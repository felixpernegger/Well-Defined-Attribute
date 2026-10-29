module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import all Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.FDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.Deriv.Basic`

Mirror of `Mathlib.Analysis.Calculus.Deriv.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Calculus.Deriv.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HasDerivAtFilter.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F)
--|    (f' : F) (L : Filter (𝕜 × 𝕜)) : Prop
--|   `f` has the derivative `f'` along the filter `L`.
--|
--|   That is, `f x' = f x + (x' - x) • f' + o(x' - x)` where `(x', x)` converges along the filter
--|   `L`.
-- total

--| def HasDerivWithinAt.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F)
--|    (f' : F) (s : Set 𝕜) (x : 𝕜) : Prop
--|   `f` has the derivative `f'` at the point `x` within the subset `s`.
--|
--|   That is, `f x' = f x + (x' - x) • f' + o(x' - x)` where `x'` converges to `x` inside `s`.
-- total

--| def HasDerivAt.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F)
--|    (f' : F) (x : 𝕜) : Prop
--|   `f` has the derivative `f'` at the point `x`.
--|
--|   That is, `f x' = f x + (x' - x) • f' + o(x' - x)` where `x'` converges to `x`.
-- total

--| def HasStrictDerivAt.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F] (f : 𝕜 → F)
--|    (f' : F) (x : 𝕜) : Prop
--|   `f` has the derivative `f'` at the point `x` in the sense of strict differentiability.
--|
--|   That is, `f y - f z = (y - z) • f' + o(y - z)` as `y, z → x`.
-- total

--| def derivWithin.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v}
--|    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : 𝕜 → F) (s : Set 𝕜) (x : 𝕜) :
--|    F
--|   Derivative of `f` at the point `x` within the set `s`, if it exists.  Zero otherwise.
--|
--|   If the derivative exists (i.e., `∃ f', HasDerivWithinAt f f' s x`), then `f x' = f x + (x' -
--|   x) • derivWithin f s x + o(x' - x)` where `x'` converges to `x` inside `s`.
-- No `UniqueDiffWithinAt 𝕜 s x`: the docstring only documents the non-differentiable junk.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] (f : 𝕜 → F) (s : Set 𝕜) (x : 𝕜) :
    derivWithin f s x if DifferentiableWithinAt 𝕜 f s x

--| def deriv.{u, v} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [AddCommGroup F]
--|    [Module 𝕜 F] [TopologicalSpace F] (f : 𝕜 → F) (x : 𝕜) : F
--|   Derivative of `f` at the point `x`, if it exists.  Zero otherwise.
--|
--|   If the derivative exists (i.e., `∃ f', HasDerivAt f f' x`), then `f x' = f x + (x' - x) •
--|   deriv f x + o(x' - x)` where `x'` converges to `x`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] (f : 𝕜 → F) (x : 𝕜) :
    deriv f x if DifferentiableAt 𝕜 f x

/-! ## Tags of operations not declared in this module -/
