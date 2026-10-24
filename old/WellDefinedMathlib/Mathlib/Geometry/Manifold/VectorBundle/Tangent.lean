import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Basic
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph
import WellDefinedMathlib.Mathlib.Topology.VectorBundle.Basic

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.VectorBundle.Tangent`

Mirror of `Mathlib.Geometry.Manifold.VectorBundle.Tangent` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Manifold.VectorBundle.Tangent`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def tangentBundleCore.{u_1, u_2, u_4, u_6} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_4}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type u_6)
--|    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
--|    VectorBundleCore 𝕜 M E ↑(atlas H M)
--|   Let `M` be a `C^1` manifold with model `I` on `(E, H)`. Then `tangentBundleCore I M` is the
--|   vector bundle core for the tangent bundle over `M`. It is indexed by the atlas of `M`, with
--|   fiber `E` and its change of coordinates from the chart `i` to the chart `j` at point `x : M`
--|   is the derivative of the composite
--|   ```
--|     I.symm   i.symm    j     I
--|   E -----> H -----> M --> H --> E
--|   …
-- total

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

--| instance instTopologicalSpaceTangentBundle.{u_1, u_2, u_4, u_6} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_4} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type u_6}
--|    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
--|    TopologicalSpace (TangentBundle I M)

--| instance TangentSpace.fiberBundle.{u_1, u_2, u_4, u_6} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_4} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type u_6}
--|    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
--|    FiberBundle E (TangentSpace I)

--| def tangentBundleModelSpaceHomeomorph.{u_1, u_2, u_4} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_4} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) :
--|    TangentBundle I H ≃ₜ ModelProd H E
--|   The canonical identification between the tangent bundle to the model space and the product, as
--|   a homeomorphism. For the diffeomorphism version, see `tangentBundleModelSpaceDiffeomorph`.
-- total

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
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners 𝕜 E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I 1 M]
    [IsManifold I' 1 M'] {N : Type*} (f : N → M) (g : N → M')
    (ϕ : (x : N) → TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) (x₀ x : N) :
  inTangentCoordinates I I' f g ϕ x₀ x if
    [f x ∈ (chartAt H (f x₀)).source, g x ∈ (chartAt H' (g x₀)).source]

/-! ## Tags of operations not declared in this module -/
