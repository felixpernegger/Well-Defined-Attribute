module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import all Mathlib.Geometry.Manifold.VectorField.LieBracket
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.VectorField.LieBracket`

Mirror of `Mathlib.Geometry.Manifold.VectorField.LieBracket` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Manifold.VectorField.LieBracket`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def VectorField.mlieBracketWithin.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {H : Type u_2} [TopologicalSpace H] {E : Type u_3}
--|    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (V W : (x : M) → TangentSpace I x)
--|    (s : Set M) (x₀ : M) : TangentSpace I x₀
--|   The Lie bracket of two vector fields in a manifold, within a set.
-- `UniqueMDiffWithinAt I s x` is not required (questionable).
-- trusted: false obligation, the unfolded body needs differentiability of `extChartAt` pullbacks at
-- an unbound point `x : E` of the model space
declare_well_defined trusted {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*}
    [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (V W : Π x : M, TangentSpace I x) (s : Set M) (x : M) :
    VectorField.mlieBracketWithin I V W s x if
      [MDifferentiableWithinAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) s x,
       MDifferentiableWithinAt I I.tangent (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) s x]

--| def VectorField.mlieBracket.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {H : Type u_2} [TopologicalSpace H] {E : Type u_3}
--|    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (V W : (x : M) → TangentSpace I x)
--|    (x₀ : M) : TangentSpace I x₀
--|   The Lie bracket of two vector fields in a manifold.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*}
    [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (V W : Π x : M, TangentSpace I x) (x : M) :
    VectorField.mlieBracket I V W x if
      [MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) x,
       MDifferentiableAt I I.tangent (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) x] by
  · exact mdifferentiableWithinAt_univ.2 h_wd_1
  · exact mdifferentiableWithinAt_univ.2 h_wd_2

/-! ## Tags of operations not declared in this module -/
