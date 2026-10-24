import Mathlib.Geometry.Manifold.MFDeriv.Defs
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.MvPolynomial.Eval
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Roots
import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.Geometry.Manifold.IsManifold.Basic
import WellDefinedMathlib.Mathlib.GroupTheory.Exponent
import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Ideal
import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Aleph

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.MFDeriv.Defs`

Mirror of `Mathlib.Geometry.Manifold.MFDeriv.Defs` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Geometry.Manifold.MFDeriv.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def DifferentiableWithinAtProp.{u_1, u_2, u_3, u_5, u_6} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {E' : Type u_5}
--|    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') (f : H → H') (s : Set H) (x : H) : Prop
--|   Property in the model space of a model with corners of being differentiable within a set at a
--|   point, when read in the model vector space. This property will be lifted to manifolds to
--|   define differentiable functions between manifolds.
-- total

--| def UniqueMDiffWithinAt.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (s : Set M) (x : M) : Prop
--|   Predicate ensuring that, at a point and within a set, a function can have at most one
--|   derivative. This is expressed using the preferred chart at the considered point.
-- total

--| def UniqueMDiffOn.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (s : Set M) : Prop
--|   Predicate ensuring that, at all points of a set, a function can have at most one derivative.
-- total

--| def MDifferentiableWithinAt.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (s : Set M) (x : M) : Prop
--|   `MDifferentiableWithinAt I I' f s x` indicates that the function `f` between manifolds has a
--|   derivative at the point `x` within the set `s`. This is a generalization of
--|   `DifferentiableWithinAt` to manifolds.
--|
--|   We require continuity in the definition, as otherwise points close to `x` in `s` could be sent
--|   by `f` outside of the chart domain around `f x`. Then the chart could do anything to the image
--|   points, and in particular by coincidence `writtenInExtChartAt I I' x f` could be
--|   differentiable, while this would not mean anything relevant.
-- total

--| def MDifferentiableAt.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (x : M) : Prop
--|   `MDifferentiableAt I I' f x` indicates that the function `f` between manifolds has a
--|   derivative at the point `x`. This is a generalization of `DifferentiableAt` to manifolds.
--|
--|   We require continuity in the definition, as otherwise points close to `x` could be sent by `f`
--|   outside of the chart domain around `f x`. Then the chart could do anything to the image
--|   points, and in particular by coincidence `writtenInExtChartAt I I' x f` could be
--|   differentiable, while this would not mean anything relevant.
-- total

--| def MDifferentiableOn.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (s : Set M) : Prop
--|   `MDifferentiableOn I I' f s` indicates that the function `f` between manifolds has a
--|   derivative within `s` at all points of `s`. This is a generalization of `DifferentiableOn` to
--|   manifolds.
-- total

--| def MDifferentiable.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') : Prop
--|   `MDifferentiable I I' f` indicates that the function `f` between manifolds has a derivative
--|   everywhere. This is a generalization of `Differentiable` to manifolds.
-- total

--| def OpenPartialHomeomorph.MDifferentiable.{u_1, u_2, u_3, u_4, u_5, u_6, u_7}
--|    {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E]
--|    [NormedSpace 𝕜 E] {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
--|    {M : Type u_4} [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5}
--|    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : OpenPartialHomeomorph M M') : Prop
--|   Prop registering if an open partial homeomorphism is a local diffeomorphism on its source
-- total

--| def HasMFDerivWithinAt.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (s : Set M) (x : M)
--|    (f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)) : Prop
--|   `HasMFDerivWithinAt I I' f s x f'` indicates that the function `f` between manifolds has, at
--|   the point `x` and within the set `s`, the derivative `f'`. Here, `f'` is a continuous linear
--|   map from the tangent space at `x` to the tangent space at `f x`.
--|
--|   This is a generalization of `HasFDerivWithinAt` to manifolds (as indicated by the prefix `m`).
--|   The order of arguments is changed as the type of the derivative `f'` depends on the choice of
--|   `x`.
--|   …
-- total

--| def HasMFDerivAt.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {E' : Type u_5} [NormedAddCommGroup E']
--|    [NormedSpace 𝕜 E'] {H' : Type u_6} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') {M' : Type u_7} [TopologicalSpace M']
--|    [ChartedSpace H' M'] (f : M → M') (x : M)
--|    (f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)) : Prop
--|   `HasMFDerivAt I I' f x f'` indicates that the function `f` between manifolds has, at the point
--|   `x`, the derivative `f'`. Here, `f'` is a continuous linear map from the tangent space at `x`
--|   to the tangent space at `f x`.
--|
--|   We require continuity in the definition, as otherwise points close to `x` in `s` could be sent
--|   by `f` outside of the chart domain around `f x`. Then the chart could do anything to the image
--|   points, and in particular by coincidence `writtenInExtChartAt I I' x f` could be
--|   differentiable, while this would not mean anything relevant.
-- total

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
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M') (s : Set M)
    (x : M) :
  mfderivWithin I I' f s x if MDifferentiableWithinAt I I' f s x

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
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M') (x : M) :
  mfderiv I I' f x if MDifferentiableAt I I' f x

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
