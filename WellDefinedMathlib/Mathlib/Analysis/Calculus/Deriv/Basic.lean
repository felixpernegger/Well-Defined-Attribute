module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.FDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Analysis.Calculus.Deriv.Basic`

The tags that can first be stated in `Mathlib.Analysis.Calculus.Deriv.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
