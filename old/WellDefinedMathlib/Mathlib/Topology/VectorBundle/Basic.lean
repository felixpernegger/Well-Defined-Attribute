import Mathlib.Topology.VectorBundle.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
import WellDefinedMathlib.Mathlib.Topology.FiberBundle.Trivialization
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Topology.VectorBundle.Basic`

Mirror of `Mathlib.Topology.VectorBundle.Basic` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Topology.VectorBundle.Basic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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

--| def Bundle.Pretrivialization.linearEquivAt.{u_1, u_2, u_3, u_4} (R : Type u_1)
--|    {B : Type u_2} {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [AddCommMonoid F] [Module R F] [(x : B) → AddCommMonoid (E x)]
--|    [(x : B) → Module R (E x)] (e : Bundle.Pretrivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Pretrivialization.IsLinear R e] (b : B) (hb : b ∈ e.baseSet) : E b ≃ₗ[R] F
--|   A pretrivialization for a vector bundle defines linear equivalences between the fibers and the
--|   model space.
-- total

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

--| def Bundle.Trivialization.linearEquivAt.{u_1, u_2, u_3, u_4} (R : Type u_1) {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [Semiring R] [TopologicalSpace F]
--|    [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)] [AddCommMonoid F]
--|    [Module R F] [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] (b : B) (hb : b ∈ e.baseSet) : E b ≃ₗ[R] F
--|   A trivialization for a vector bundle defines linear equivalences between the fibers and the
--|   model space.
-- total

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
    Bundle.Trivialization.symmₗ R e b if b ∈ e.baseSet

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
    Bundle.Trivialization.linearMapAt R e b if b ∈ e.baseSet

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

--| def Bundle.zeroSection.{u_2, u_3, u_4} {B : Type u_2} (F : Type u_3) (E : B → Type u_4)
--|    [(x : B) → Zero (E x)] : B → Bundle.TotalSpace F E
--|   The zero section of a vector bundle
-- total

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

--| def Bundle.Trivialization.continuousLinearEquivAt.{u_1, u_2, u_3, u_4} (R : Type u_1)
--|    {B : Type u_2} {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
--|    [(x : B) → TopologicalSpace (E x)] [FiberBundle F E]
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj)
--|    [Bundle.Trivialization.IsLinear R e] (b : B) (hb : b ∈ e.baseSet) : E b ≃L[R] F
--|   In a vector bundle, a trivialization in the fiber (which is a priori only linear) is in fact a
--|   continuous linear equiv between the fibers and the model fiber.
-- total

--| def VectorBundle.continuousLinearEquivAt.{u_1, u_2, u_3, u_4} (R : Type u_1)
--|    {B : Type u_2} (F : Type u_3) (E : B → Type u_4) [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [TopologicalSpace (Bundle.TotalSpace F E)]
--|    [(x : B) → TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle R F E] (b : B) :
--|    E b ≃L[R] F
--|   A continuous linear equivalence between the fiber at `b` and the model fiber, induced by the
--|   preferred trivialisation at each `b`.
-- `b` is always in the base set of `trivializationAt F E b`.
-- total

--| def trivialVectorBundleCore.{u_1, u_2, u_3, u_5} (R : Type u_1) (B : Type u_2)
--|    (F : Type u_3) [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] (ι : Type u_5) [Inhabited ι] : VectorBundleCore R B F ι
--|   The trivial vector bundle core, in which all the changes of coordinates are the identity.
-- total

--| def VectorBundleCore.toFiberBundleCore.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) :
--|    FiberBundleCore ι B F
--|   Natural identification to a `FiberBundleCore`.
-- total

--| def VectorBundleCore.Index.{u_5} {ι : Type u_5} : Type u_5
--|   The index set of a vector bundle core, as a convenience function for dot notation
-- total

--| def VectorBundleCore.Base.{u_2} {B : Type u_2} : Type u_2
--|   The base space of a vector bundle core, as a convenience function for dot notation
-- total

--| def VectorBundleCore.Fiber.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) : B → Type u_3
--|   The fiber of a vector bundle core, as a convenience function for dot notation and typeclass
--|   inference
-- total

--| instance VectorBundleCore.topologicalSpaceFiber.{u_1, u_2, u_3, u_5} {R : Type u_1}
--|    {B : Type u_2} {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι)
--|    (x : B) : TopologicalSpace (Z.Fiber x)

--| instance VectorBundleCore.addCommGroupFiber.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) (x : B) :
--|    AddCommGroup (Z.Fiber x)

--| instance VectorBundleCore.moduleFiber.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) (x : B) :
--|    Module R (Z.Fiber x)

--| def VectorBundleCore.proj.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) :
--|    Bundle.TotalSpace F Z.Fiber → B
--|   The projection from the total space of a fiber bundle core, on its base.
-- total

--| def VectorBundleCore.TotalSpace.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) :
--|    Type (max u_2 u_3)
--|   The total space of the vector bundle, as a convenience function for dot notation. It is by
--|   definition equal to `Bundle.TotalSpace F Z.Fiber`.
-- total

--| def VectorBundleCore.trivChange.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) (i j : ι) :
--|    OpenPartialHomeomorph (B × F) (B × F)
--|   Local homeomorphism version of the trivialization change.
-- total

--| instance VectorBundleCore.toTopologicalSpace.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) :
--|    TopologicalSpace Z.TotalSpace

--| def VectorBundleCore.localTriv.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) (i : ι) :
--|    Bundle.Trivialization F Bundle.TotalSpace.proj
--|   One of the standard local trivializations of a vector bundle constructed from core, taken by
--|   considering this in particular as a fiber bundle constructed from core.
-- total

--| def VectorBundleCore.localTrivAt.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) (b : B) :
--|    Bundle.Trivialization F Bundle.TotalSpace.proj
--|   Preferred local trivialization of a vector bundle constructed from core, at a given point, as
--|   a bundle trivialization
-- total

--| instance VectorBundleCore.fiberBundle.{u_1, u_2, u_3, u_5} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} [NontriviallyNormedField R] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] {ι : Type u_5} (Z : VectorBundleCore R B F ι) :
--|    FiberBundle F Z.Fiber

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

--| def VectorPrebundle.toFiberPrebundle.{u_1, u_2, u_3, u_4} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [(x : B) → TopologicalSpace (E x)]
--|    (a : VectorPrebundle R F E) : FiberPrebundle F E
--|   Natural identification of `VectorPrebundle` as a `FiberPrebundle`.
-- total

--| def VectorPrebundle.totalSpaceTopology.{u_1, u_2, u_3, u_4} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [(x : B) → TopologicalSpace (E x)]
--|    (a : VectorPrebundle R F E) : TopologicalSpace (Bundle.TotalSpace F E)
--|   Topology on the total space that will make the prebundle into a bundle.
-- total

--| def VectorPrebundle.trivializationOfMemPretrivializationAtlas.{u_1, u_2, u_3, u_4}
--|    {R : Type u_1} {B : Type u_2} {F : Type u_3} {E : B → Type u_4}
--|    [NontriviallyNormedField R] [(x : B) → AddCommMonoid (E x)]
--|    [(x : B) → Module R (E x)] [NormedAddCommGroup F] [NormedSpace R F]
--|    [TopologicalSpace B] [(x : B) → TopologicalSpace (E x)] (a : VectorPrebundle R F E)
--|    {e : Bundle.Pretrivialization F Bundle.TotalSpace.proj}
--|    (he : e ∈ a.pretrivializationAtlas) : Bundle.Trivialization F Bundle.TotalSpace.proj
--|   Promotion from a `Pretrivialization` in the `pretrivializationAtlas` of a `VectorPrebundle` to
--|   a `Trivialization`.
-- total

--| def VectorPrebundle.toFiberBundle.{u_1, u_2, u_3, u_4} {R : Type u_1} {B : Type u_2}
--|    {F : Type u_3} {E : B → Type u_4} [NontriviallyNormedField R]
--|    [(x : B) → AddCommMonoid (E x)] [(x : B) → Module R (E x)] [NormedAddCommGroup F]
--|    [NormedSpace R F] [TopologicalSpace B] [(x : B) → TopologicalSpace (E x)]
--|    (a : VectorPrebundle R F E) : FiberBundle F E
--|   Make a `FiberBundle` from a `VectorPrebundle`; auxiliary construction for
--|   `VectorPrebundle.toVectorBundle`.
-- total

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
