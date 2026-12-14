module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.IsManifold.Basic`

The tags that can first be stated in `Mathlib.Geometry.Manifold.IsManifold.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def tangentSpaceCast.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (x y : M) :
--|    TangentSpace I x ≃L[𝕜] TangentSpace I y
--|   Definitional identification between the tangent space of a manifold at two points. This only
--|   makes sense mathematically when `x = y`.
-- The docstring: "This only makes sense mathematically when `x = y`." (Used with
-- `f₁ x = f x` in `HasMFDerivWithinAt.congr_of_eventuallyEq`.)
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x y : M) :
  tangentSpaceCast I x y if x = y

/-! ## Tags of operations not declared in this module -/
