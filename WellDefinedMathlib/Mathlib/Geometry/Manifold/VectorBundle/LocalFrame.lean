module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Well-definedness tags for `Mathlib.Geometry.Manifold.VectorBundle.LocalFrame`

The tags that can first be stated in `Mathlib.Geometry.Manifold.VectorBundle.LocalFrame` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def IsLocalFrameOn.coeff.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    {H : Type u_3} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type u_4}
--|    [TopologicalSpace M] [ChartedSpace H M] {F : Type u_5} [NormedAddCommGroup F]
--|    [NormedSpace 𝕜 F] {V : M → Type u_6} [TopologicalSpace (Bundle.TotalSpace F V)]
--|    [(x : M) → AddCommGroup (V x)] [(x : M) → Module 𝕜 (V x)]
--|    [(x : M) → TopologicalSpace (V x)] [FiberBundle F V] {ι : Type u_7}
--|    {s : ι → (x : M) → V x} {u : Set M} {n : WithTop ℕ∞} (hs : IsLocalFrameOn I F n s u)
--|    (i : ι) (x : M) : V x →ₗ[𝕜] 𝕜
--|   Coefficients of a section `s` of `V` w.r.t. a local frame `{s i}` on `u`. Outside of `u`, this
--|   returns the junk value 0.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] {ι : Type*} {s : ι → (x : M) → V x} {u : Set M} {n : WithTop ℕ∞}
    (hs : IsLocalFrameOn I F n s u) (i : ι) (x : M) :
    hs.coeff i x if x ∈ u

--| def Bundle.Trivialization.localFrame.{u_1, u_4, u_5, u_6, u_7} {𝕜 : Type u_1}
--|    [NontriviallyNormedField 𝕜] {M : Type u_4} [TopologicalSpace M] {F : Type u_5}
--|    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type u_6}
--|    [TopologicalSpace (Bundle.TotalSpace F V)] [(x : M) → AddCommGroup (V x)]
--|    [(x : M) → Module 𝕜 (V x)] [(x : M) → TopologicalSpace (V x)] [FiberBundle F V]
--|    [VectorBundle 𝕜 F V] {ι : Type u_7}
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj) [MemTrivializationAtlas e]
--|    (b : Module.Basis ι 𝕜 F) : ι → (x : M) → V x
--|   The local frame on `V` induced by a compatible local trivialization `e` of `V` and a basis `b`
--|   of the model fiber `F`. Use `e.localFrame b i` to access the `i`-th section in that frame.
--|
--|   If `x` is outside of `e.baseSet`, this returns the junk value 0.
declare_well_defined {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [TopologicalSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type*}
    [TopologicalSpace (Bundle.TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
    [∀ x : M, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V] {ι : Type*}
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι 𝕜 F) (i : ι) (x : M) :
    e.localFrame b i x if x ∈ e.baseSet

--| def Bundle.Trivialization.localFrameCoeff.{u_1, u_2, u_3, u_4, u_5, u_6, u_7}
--|    {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E]
--|    [NormedSpace 𝕜 E] {H : Type u_3} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
--|    {M : Type u_4} [TopologicalSpace M] [ChartedSpace H M] {F : Type u_5}
--|    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type u_6}
--|    [TopologicalSpace (Bundle.TotalSpace F V)] [(x : M) → AddCommGroup (V x)]
--|    [(x : M) → Module 𝕜 (V x)] [(x : M) → TopologicalSpace (V x)] [FiberBundle F V]
--|    [VectorBundle 𝕜 F V] {ι : Type u_7}
--|    (e : Bundle.Trivialization F Bundle.TotalSpace.proj) [MemTrivializationAtlas e]
--|    (b : Module.Basis ι 𝕜 F) [ContMDiffVectorBundle 1 F V I] (i : ι) (x : M) :
--|    V x →ₗ[𝕜] 𝕜
--|   Coefficients of a section `s` of `V` w.r.t. the local frame `b.localFrame e i`.
--|
--|   If x is outside of `e.baseSet`, this returns the junk value 0.
-- trusted: false obligation, the unfolded body is a function of an unbound point `x` needing `x ∈
-- e.baseSet` everywhere
declare_well_defined trusted {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {V : M → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I] {ι : Type*}
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F V → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι 𝕜 F) (i : ι) (x : M) :
    e.localFrameCoeff I b i x if x ∈ e.baseSet

/-! ## Tags of operations not declared in this module -/
