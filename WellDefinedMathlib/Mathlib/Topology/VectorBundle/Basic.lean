module

public import Mathlib.Topology.VectorBundle.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import WellDefinedMathlib.Mathlib.Topology.FiberBundle.Trivialization
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Well-definedness tags for `Mathlib.Topology.VectorBundle.Basic`

The tags that can first be stated in `Mathlib.Topology.VectorBundle.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Bundle.Pretrivialization.symmₗ.{u_1, u_2, u_3, u_4} (R : Type u_1) {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [AddCommMonoid F] [Module R F] [(x : B) → AddCommMonoid (E x)]
--|    [(x : B) → Module R (E x)] (e : Bundle.Pretrivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Pretrivialization.IsLinear R e] (b : B) : F →ₗ[R] E b
--|   A fiberwise linear inverse to `e`.
declare_well_defined {R B F : Type*} {E : B → Type*} [Semiring R] [TopologicalSpace F]
    [TopologicalSpace B] [AddCommMonoid F] [Module R F] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module R (E x)]
    (e : Bundle.Pretrivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] (b : B) :
    Bundle.Pretrivialization.symmₗ R e b if b ∈ e.baseSet

--| def Bundle.Pretrivialization.linearMapAt.{u_1, u_2, u_3, u_4} (R : Type u_1)
--|    {B : Type u_2} {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [AddCommMonoid F] [Module R F] [(x : B) → AddCommMonoid (E x)]
--|    [(x : B) → Module R (E x)] (e : Bundle.Pretrivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Pretrivialization.IsLinear R e] (b : B) : E b →ₗ[R] F
--|   A fiberwise linear map equal to `e` on `e.baseSet`.
-- Not named by a junk hit; same "junk values outside the base set" pattern as `symmₗ`.
declare_well_defined {R B F : Type*} {E : B → Type*} [Semiring R] [TopologicalSpace F]
    [TopologicalSpace B] [AddCommMonoid F] [Module R F] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module R (E x)]
    (e : Bundle.Pretrivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] (b : B) :
    Bundle.Pretrivialization.linearMapAt R e b if b ∈ e.baseSet

--| def Bundle.Trivialization.symmₗ.{u_1, u_2, u_3, u_4} (R : Type u_1) {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
--|    [Module R F] [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] (b : B) : F →ₗ[R] E b
--|   A fiberwise linear inverse to `e`.
declare_well_defined {R B F : Type*} {E : B → Type*} [Semiring R] [TopologicalSpace F]
    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
    [Module R F] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] (b : B) :
    Bundle.Trivialization.symmₗ R e b if b ∈ e.baseSet by
  · exact h_wd

--| def Bundle.Trivialization.linearMapAt.{u_1, u_2, u_3, u_4} (R : Type u_1) {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
--|    [Module R F] [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] (b : B) : E b →ₗ[R] F
--|   A fiberwise linear map equal to `e` on `e.baseSet`.
-- Not named by a junk hit; same "junk values outside the base set" pattern as `symmₗ`.
declare_well_defined {R B F : Type*} {E : B → Type*} [Semiring R] [TopologicalSpace F]
    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
    [Module R F] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] (b : B) :
    Bundle.Trivialization.linearMapAt R e b if b ∈ e.baseSet by
  · exact h_wd

--| def Bundle.Trivialization.coordChangeL.{u_1, u_2, u_3, u_4} (R : Type u_1) {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
--|    [Module R F] [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)]
--|    (e e' : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] [Bundle.Trivialization.IsLinear R e'] (b : B) :
--|    F ≃L[R] F
--|   A coordinate change function between two trivializations, as a continuous linear equivalence.
--|   Defined to be the identity when `b` does not lie in the base set of both trivializations.
-- Not named by a junk hit; same "junk values outside the base set" pattern.
declare_well_defined {R B F : Type*} {E : B → Type*} [Semiring R] [TopologicalSpace F]
    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
    [Module R F] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (e e' : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] [e'.IsLinear R] (b : B) :
    Bundle.Trivialization.coordChangeL R e e' b if [b ∈ e.baseSet, b ∈ e'.baseSet]

--| def Bundle.Trivialization.continuousLinearMapAt.{u_1, u_2, u_3, u_4} (R : Type u_1)
--|    {B : Type u_2} {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
--|    [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] (b : B) : E b →L[R] F
--|   Forward map of `Bundle.Trivialization.continuousLinearEquivAt` (only propositionally equal),
--|   defined everywhere (`0` outside domain).
-- Not named by a junk hit; same "junk values outside the base set" pattern as `symmL`.
declare_well_defined {R B F : Type*} {E : B → Type*} [NontriviallyNormedField R]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [NormedAddCommGroup F] [NormedSpace R F]
    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] (b : B) :
    Bundle.Trivialization.continuousLinearMapAt R e b if b ∈ e.baseSet

--| def Bundle.Trivialization.symmL.{u_1, u_2, u_3, u_4} (R : Type u_1) {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
--|    [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] (b : B) : F →L[R] E b
--|   Backwards map of `Bundle.Trivialization.continuousLinearEquivAt`, defined everywhere.
declare_well_defined {R B F : Type*} {E : B → Type*} [NontriviallyNormedField R]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [NormedAddCommGroup F] [NormedSpace R F]
    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B))
    [e.IsLinear R] (b : B) :
    Bundle.Trivialization.symmL R e b if b ∈ e.baseSet

--| def VectorPrebundle.coordChange.{u_1, u_2, u_3, u_4} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [(x : B) → TopologicalSpace (E x)]
--|    (a : VectorPrebundle R F E)
--|    {e e' : Bundle.Pretrivialization F Bundle.TotalSpace.proj}
--|    (he : e ∈ a.pretrivializationAtlas) (he' : e' ∈ a.pretrivializationAtlas) (b : B) :
--|    F →L[R] F
--|   A randomly chosen coordinate change on a `VectorPrebundle`, given by the field
--|   `exists_coordChange`.
-- A `Classical.choose`, determined only on `e.baseSet ∩ e'.baseSet` (`coordChange_apply`).
declare_well_defined {R B F : Type*} {E : B → Type*} [NontriviallyNormedField R]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [NormedAddCommGroup F] [NormedSpace R F]
    [TopologicalSpace B] [∀ x, TopologicalSpace (E x)] (a : VectorPrebundle R F E)
    {e e' : Bundle.Pretrivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → B)}
    (he : e ∈ a.pretrivializationAtlas) (he' : e' ∈ a.pretrivializationAtlas) (b : B) :
  a.coordChange he he' b if [b ∈ e.baseSet, b ∈ e'.baseSet]

--| def ContinuousLinearMap.inCoordinates.{u_2, u_3, u_4, u_5, u_6, u_7, u_8, u_9}
--|    {B : Type u_2} (F : Type u_3) (E : B → Type u_4) [(x : B) → AddCommMonoid (E x)]
--|    [NormedAddCommGroup F] [TopologicalSpace B] [(x : B) → TopologicalSpace (E x)]
--|    {𝕜₁ : Type u_5} {𝕜₂ : Type u_6} [NontriviallyNormedField 𝕜₁]
--|    [NontriviallyNormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} {B' : Type u_7} [TopologicalSpace B']
--|    [NormedSpace 𝕜₁ F] [(x : B) → Module 𝕜₁ (E x)]
--|    [TopologicalSpace (Bundle.TotalSpace F E)] (F' : Type u_8) [NormedAddCommGroup F']
--|    [NormedSpace 𝕜₂ F'] (E' : B' → Type u_9) [(x : B') → AddCommMonoid (E' x)]
--|    [(x : B') → Module 𝕜₂ (E' x)] [TopologicalSpace (Bundle.TotalSpace F' E')]
--|    [FiberBundle F E] [VectorBundle 𝕜₁ F E] [(x : B') → TopologicalSpace (E' x)]
--|    [FiberBundle F' E'] [VectorBundle 𝕜₂ F' E'] (x₀ x : B) (y₀ y : B')
--|    (ϕ : E x →SL[σ] E' y) : F →SL[σ] F'
--|   When `ϕ` is a continuous (semi)linear map between the fibers `E x` and `E' y` of two vector
--|   bundles `E` and `E'`, `ContinuousLinearMap.inCoordinates F E F' E' x₀ x y₀ y ϕ` is a
--|   coordinate change of this continuous linear map w.r.t. the chart around `x₀` and the chart
--|   around `y₀`.
--|
--|   It is defined by composing `ϕ` with appropriate coordinate changes given by the vector bundles
--|   `E` and `E'`. We use the operations `Bundle.Trivialization.continuousLinearMapAt` and
--|   …
-- Questionable: documented as "defined everywhere", but outside the
-- base sets it uses the junk `0` of `continuousLinearMapAt` and `symmL` (see `inCoordinates_eq`).
declare_well_defined {B : Type*} (F : Type*) (E : B → Type*) [∀ x, AddCommMonoid (E x)]
    [NormedAddCommGroup F] [TopologicalSpace B] [∀ x, TopologicalSpace (E x)] {𝕜₁ 𝕜₂ : Type*}
    [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} {B' : Type*}
    [TopologicalSpace B'] [NormedSpace 𝕜₁ F] [∀ x, Module 𝕜₁ (E x)]
    [TopologicalSpace (Bundle.TotalSpace F E)] (F' : Type*) [NormedAddCommGroup F']
    [NormedSpace 𝕜₂ F'] (E' : B' → Type*) [∀ x, AddCommMonoid (E' x)] [∀ x, Module 𝕜₂ (E' x)]
    [TopologicalSpace (Bundle.TotalSpace F' E')] [FiberBundle F E] [VectorBundle 𝕜₁ F E]
    [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜₂ F' E'] (x₀ x : B)
    (y₀ y : B') (ϕ : E x →SL[σ] E' y) :
  ContinuousLinearMap.inCoordinates F E F' E' x₀ x y₀ y ϕ if
    [x ∈ (trivializationAt F E x₀).baseSet, y ∈ (trivializationAt F' E' y₀).baseSet]

/-! ## Tags of operations not declared in this module -/
