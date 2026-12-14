module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.IsManifold.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.MFDeriv.Defs`

The tags that can first be stated in `Mathlib.Geometry.Manifold.MFDeriv.Defs` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def mfderivWithin.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (s : Set M) (x : M) :
--|    TangentSpace I x →L[𝕜] TangentSpace I' (f x)
--|   `mfderivWithin I I' f s x`, given a function `f` between two manifolds, is the derivative of
--|   `f` at `x` within `s`, as a continuous linear map from the tangent space at `x` to the tangent
--|   space at `f x`.
-- Questionable: only the undocumented non-differentiable junk `0`
-- (`mfderivWithin_zero_of_not_mdifferentiableWithinAt`); no `UniqueMDiffWithinAt I s x`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M') (s : Set M)
    (x : M) :
  mfderivWithin I I' f s x if MDifferentiableWithinAt I I' f s x by
  · exact h_wd.2

--| def mfderiv.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (x : M) :
--|    TangentSpace I x →L[𝕜] TangentSpace I' (f x)
--|   `mfderiv I I' f x`, given a function `f` between two manifolds, is the derivative of `f` at
--|   `x`, as a continuous linear map from the tangent space at `x` to the tangent space at `f x`.
-- `0` if `f` is not differentiable at `x` (`mfderiv_zero_of_not_mdifferentiableAt`).
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M') (x : M) :
  mfderiv I I' f x if MDifferentiableAt I I' f x by
  · exact ((mdifferentiableAt_iff _ _).1 h_wd).2

--| def tangentMapWithin.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (s : Set M) :
--|    TangentBundle I M → TangentBundle I' M'
--|   `tangentMapWithin I I' f s` is the derivative of `f : M → M'` within a set `s`, as a map
--|   between the tangent bundles `TM` and `TM'`.
-- Questionable: the fibre part is `mfderivWithin`, junk `0` where `f` is not
-- differentiable; no `UniqueMDiffWithinAt I s p.proj`, as for `mfderivWithin`.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M') (s : Set M)
    (p : TangentBundle I M) :
  tangentMapWithin I I' f s p if MDifferentiableWithinAt I I' f s p.proj

--| def tangentMap.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') : TangentBundle I M → TangentBundle I' M'
--|   `tangentMap I I' f` is the derivative of `f : M → M'` as a map between the tangent bundles
--|   `TM` and `TM'`.
-- The fibre part is `mfderiv`, junk `0` where `f` is not differentiable.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M')
    (p : TangentBundle I M) :
  tangentMap I I' f p if MDifferentiableAt I I' f p.proj

/-! ## Tags of operations not declared in this module -/
