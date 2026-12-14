module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.MFDeriv.Defs
public import WellDefinedMathlib.Mathlib.Topology.VectorBundle.Basic

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.VectorBundle.Tangent`

The tags that can first be stated in `Mathlib.Geometry.Manifold.VectorBundle.Tangent` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| abbrev tangentCoordChange.{u_1, u_2, u_4, u_6} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_4}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_6}
--|    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (x y : M) : M → E →L[𝕜] E
--|   In a manifold `M`, given two preferred charts indexed by `x y : M`, `tangentCoordChange I x y`
--|   is the family of derivatives of the corresponding change-of-coordinates map. It takes junk
--|   values outside the intersection of the sources of the two charts.
--|
--|   Note that this definition takes advantage of the fact that `tangentBundleCore` has the same
--|   base sets as the preferred charts of the base manifold.
-- `tangentCoordChange` is an `abbrev`; the pattern keeps it as the head.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (x y z : M) :
    tangentCoordChange I x y z if [z ∈ (extChartAt I x).source, z ∈ (extChartAt I y).source]

--| def inTangentCoordinates.{u_1, u_2, u_3, u_4, u_5, u_6, u_7, u_9} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {E' : Type u_3} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H : Type u_4}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {H' : Type u_5}
--|    [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H') {M : Type u_6}
--|    [TopologicalSpace M] [ChartedSpace H M] {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] [IsManifold I 1 M] [IsManifold I' 1 M'] {N : Type u_9}
--|    (f : N → M) (g : N → M')
--|    (ϕ : (x : N) → TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) :
--|    N → N → E →L[𝕜] E'
--|   When `ϕ x` is a continuous linear map that changes vectors in charts around `f x` to vectors
--|   in charts around `g x`, `inTangentCoordinates I I' f g ϕ x₀ x` is a coordinate change of this
--|   continuous linear map that makes sense from charts around `f x₀` to charts around `g x₀` by
--|   composing it with appropriate coordinate changes.
--|
--|   This is the underlying function of the trivializations of the hom of (pullbacks of) tangent
--|   spaces.
-- As `ContinuousLinearMap.inCoordinates`: the coordinate changes are junk (`0`) outside the
-- chart sources (see `inTangentCoordinates_eq`).
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners 𝕜 E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I 1 M]
    [IsManifold I' 1 M'] {N : Type*} (f : N → M) (g : N → M')
    (ϕ : (x : N) → TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) (x₀ x : N) :
  inTangentCoordinates I I' f g ϕ x₀ x if
    [f x ∈ (chartAt H (f x₀)).source, g x ∈ (chartAt H' (g x₀)).source] by
  · simpa using h_wd_1
  · simpa using h_wd_2

/-! ## Tags of operations not declared in this module -/
