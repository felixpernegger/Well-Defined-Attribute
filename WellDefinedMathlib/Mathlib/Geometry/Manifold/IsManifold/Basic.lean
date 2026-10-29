module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.IsManifold.Basic`

Mirror of `Mathlib.Geometry.Manifold.IsManifold.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Geometry.Manifold.IsManifold.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ModelWithCorners.ofTargetUniv.{u_1, u_2, u_3} (𝕜 : Type u_1)
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (φ : PartialEquiv H E)
--|    (hsource : φ.source = Set.univ) (htarget : φ.target = Set.univ)
--|    (hcont : Continuous ↑φ) (hcont_inv : Continuous ↑φ.symm) : ModelWithCorners 𝕜 E H
--|   If a model with corners has full range, the `convex_range'` condition is satisfied.
-- total

--| def modelWithCornersSelf.{u_1, u_2} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    (E : Type u_2) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : ModelWithCorners 𝕜 E E
--|   A vector space is a model with corners, denoted as `𝓘(𝕜, E)` within the `Manifold` namespace.
-- total

--| def ModelWithCorners.toFun'.{u_1, u_2, u_3} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (e : ModelWithCorners 𝕜 E H) : H → E
--|   Coercion of a model with corners to a function. We don't use `e.toFun` because it is actually
--|   `e.toPartialEquiv.toFun`, so `simp` will apply lemmas about `toPartialEquiv`. While we may
--|   want to switch to this behavior later, doing it mid-port will break a lot of proofs.
-- The source of a model with corners is `univ`.
-- total

--| instance ModelWithCorners.instCoeFunForall.{u_1, u_2, u_3} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] : CoeFun (ModelWithCorners 𝕜 E H) fun x ↦ H → E

--| def ModelWithCorners.symm.{u_1, u_2, u_3} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : PartialEquiv E H
--|   The inverse to a model with corners, only registered as a `PartialEquiv`.
-- The inverse as a bundled `PartialEquiv` (target `range I`).
-- total

--| def ModelWithCorners.Simps.apply.{u_4, u_5, u_6} (𝕜 : Type u_4)
--|    [NontriviallyNormedField 𝕜] (E : Type u_5) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    (H : Type u_6) [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : H → E
--|   See Note [custom simps projection]. We need to specify this projection explicitly in this
--|   case, because it is a composition of multiple projections.
-- skip: custom simps projection

--| def ModelWithCorners.Simps.symm_apply.{u_4, u_5, u_6} (𝕜 : Type u_4)
--|    [NontriviallyNormedField 𝕜] (E : Type u_5) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    (H : Type u_6) [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : E → H
--|   See Note [custom simps projection]
-- skip: custom simps projection

--| def ModelWithCorners.ofConvexRange.{u_4, u_5} {E : Type u_4} [NormedAddCommGroup E]
--|    [NormedSpace ℝ E] {H : Type u_5} [TopologicalSpace H] (φ : PartialEquiv H E)
--|    (hsource : φ.source = Set.univ) (htarget : Convex ℝ φ.target)
--|    (hcont : Continuous ↑φ) (hcont_inv : Continuous ↑φ.symm)
--|    (hint : (interior φ.target).Nonempty) : ModelWithCorners ℝ E H
--|   Construct a model with corners over `ℝ` from a continuous partial equiv with convex range.
-- total

--| def ModelWithCorners.prod.{u, v, w, v', w'} {𝕜 : Type u} [NontriviallyNormedField 𝕜]
--|    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type w}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {E' : Type v'}
--|    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type w'} [TopologicalSpace H']
--|    (I' : ModelWithCorners 𝕜 E' H') : ModelWithCorners 𝕜 (E × E') (ModelProd H H')
--|   Given two model_with_corners `I` on `(E, H)` and `I'` on `(E', H')`, we define the model with
--|   corners `I.prod I'` on `(E × E', ModelProd H H')`. This appears in particular for the manifold
--|   structure on the tangent bundle to a manifold modelled on `(E, H)`: it will be modelled on `(E
--|   × E, H × E)`. See note [Manifold type tags] for explanation about `ModelProd H H'` vs `H ×
--|   H'`.
-- total

--| def ModelWithCorners.pi.{u, v, w, u'} {𝕜 : Type u} [NontriviallyNormedField 𝕜]
--|    {ι : Type v} [Fintype ι] {E : ι → Type w} [(i : ι) → NormedAddCommGroup (E i)]
--|    [(i : ι) → NormedSpace 𝕜 (E i)] {H : ι → Type u'} [(i : ι) → TopologicalSpace (H i)]
--|    (I : (i : ι) → ModelWithCorners 𝕜 (E i) (H i)) :
--|    ModelWithCorners 𝕜 ((i : ι) → E i) (ModelPi H)
--|   Given a finite family of `ModelWithCorners` `I i` on `(E i, H i)`, we define the model with
--|   corners `pi I` on `(Π i, E i, ModelPi H)`. See note [Manifold type tags] for explanation about
--|   `ModelPi H`.
-- total

--| abbrev ModelWithCorners.tangent.{u, v, w} {𝕜 : Type u} [NontriviallyNormedField 𝕜]
--|    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type w}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) :
--|    ModelWithCorners 𝕜 (E × E) (ModelProd H E)
--|   Special case of product model with corners, which is trivial on the second factor. This shows
--|   up as the model to tangent bundles.
-- total

--| def ModelWithCorners.toHomeomorph.{u_1, u_2, u_3} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] :
--|    H ≃ₜ E
--|   If `I` is a `ModelWithCorners.Boundaryless` model, then it is a homeomorphism.
-- total

--| def contDiffPregroupoid.{u_1, u_2, u_3} (n : WithTop ℕ∞) {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) : Pregroupoid H
--|   Given a model with corners `(E, H)`, we define the pregroupoid of `C^n` transformations of `H`
--|   as the maps that are `C^n` when read in `E` through `I`.
-- total

--| def contDiffGroupoid.{u_1, u_2, u_3} (n : WithTop ℕ∞) {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) :
--|    StructureGroupoid H
--|   Given a model with corners `(E, H)`, we define the groupoid of invertible `C^n`
--|   transformations of `H` as the invertible maps that are `C^n` when read in `E` through `I`.
-- total

--| def IsManifold.maximalAtlas.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞)
--|    (M : Type u_4) [TopologicalSpace M] [ChartedSpace H M] :
--|    Set (OpenPartialHomeomorph M H)
--|   The maximal atlas of `M` for the `C^n` manifold with corners structure corresponding to the
--|   model with corners `I`.
-- total

--| def TangentSpace.{u, u_1, u_2, u_3} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_2}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_3}
--|    [TopologicalSpace M] [ChartedSpace H M] (_x : M) : Type u
--|   The tangent space at a point of the manifold `M`. It is just `E`. We could use instead
--|   `(tangentBundleCore I M).toFiberBundleCore.fiber x`, but we use `E` to help the kernel.
--|
--|   The definition of `TangentSpace` is not reducible so that type class inference does not pick
--|   wrong instances.
-- total

--| instance instModuleTangentSpace.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (_x : M) : Module 𝕜 (TangentSpace I _x)

--| instance instAddCommGroupTangentSpace.{u_1, u_2, u_3, u_4} {𝕜 : Type u_2}
--|    [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (_x : M) : AddCommGroup (TangentSpace I _x)

--| instance instTopologicalSpaceTangentSpace.{u_1, u_2, u_3, u_4} {𝕜 : Type u_2}
--|    [NontriviallyNormedField 𝕜] {E : Type u_1} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (_x : M) :
--|    TopologicalSpace (TangentSpace I _x)

--| def tangentSpaceCastModel.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] (x : M) : TangentSpace I x ≃L[𝕜] E
--|   Definitional identification between the tangent space of a manifold at a point and the model
--|   space. *Do not use*, unless when setting up foundational properties of the tangent space: this
--|   definition is a technical detail related to our specific implementation of tangent spaces, but
--|   it has no mathematical meaning. The mathematically meaningful version of this definition is
--|   the derivative of the extended chart at `x`, in its `mvfderiv` version.
-- skip: implementation detail of the tangent space ("*Do not use*", "no mathematical meaning")

--| def NormedSpace.fromTangentSpace.{u_1, u_2} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (v : E) :
--|    TangentSpace (modelWithCornersSelf 𝕜 E) v ≃L[𝕜] E
--|   Identifying the tangent space at a normed space with the normed space itself. This canonical
--|   identification (which, in mathlib, is implemented using an abuse of definitional equality) is
--|   very prevalent in a number of places: this device allows making it explicit.
-- total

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

--| abbrev TangentBundle.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜]
--|    {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type u_3}
--|    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type u_4)
--|    [TopologicalSpace M] [ChartedSpace H M] : Type (max u_4 u_2)
--|   The tangent bundle to a manifold, as a Sigma type. Defined in terms of `Bundle.TotalSpace` to
--|   be able to put a suitable topology on it.
-- total

/-! ## Tags of operations not declared in this module -/
