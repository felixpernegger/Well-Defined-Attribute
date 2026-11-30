module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.Analysis.InnerProductSpace.PiL2`

Mirror of `Mathlib.Analysis.InnerProductSpace.PiL2` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.InnerProductSpace.PiL2`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance PiLp.innerProductSpace.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {ι : Type u_7}
--|    [Fintype ι] (f : ι → Type u_8) [(i : ι) → NormedAddCommGroup (f i)]
--|    [(i : ι) → InnerProductSpace 𝕜 (f i)] : InnerProductSpace 𝕜 (PiLp 2 f)

--| abbrev EuclideanSpace.{u_7, u_8} (𝕜 : Type u_7) (n : Type u_8) : Type (max u_7 u_8)
--|   The standard real/complex Euclidean space, functions on a finite type. For an `n`-dimensional
--|   space use `EuclideanSpace 𝕜 (Fin n)`.
--|
--|   For the case when `n = Fin _`, there is `!₂[x, y, ...]` notation for building elements of this
--|   type, analogous to `![x, y, ...]` notation.
-- total

--| def EuclideanSpace.restrict₂.{u_2, u_3} {ι' : Type u_2} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {I J : Finset ι'} (hIJ : I ⊆ J) : EuclideanSpace 𝕜 ↥J →L[𝕜] EuclideanSpace 𝕜 ↥I
--|   The restriction from `EuclideanSpace 𝕜 J` to `EuclideanSpace 𝕜 I` when `I ⊆ J`.
-- total

--| def DirectSum.IsInternal.isometryL2OfOrthogonalFamily.{u_1, u_3, u_4} {ι : Type u_1}
--|    {𝕜 : Type u_3} [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] {V : ι → Submodule 𝕜 E}
--|    (hV : DirectSum.IsInternal V)
--|    (hV' : OrthogonalFamily 𝕜 (fun i ↦ ↥(V i)) fun i ↦ (V i).subtypeₗᵢ) :
--|    E ≃ₗᵢ[𝕜] PiLp 2 fun i ↦ ↥(V i)
--|   A finite, mutually orthogonal family of subspaces of `E`, which span `E`, induce an isometry
--|   from `E` to `PiLp 2` of the subspaces equipped with the `L2` inner product.
-- total

--| abbrev EuclideanSpace.equiv.{u_1, u_3} (ι : Type u_1) (𝕜 : Type u_3) [RCLike 𝕜] :
--|    EuclideanSpace 𝕜 ι ≃L[𝕜] ι → 𝕜
--|   A shorthand for `PiLp.continuousLinearEquiv`.
-- total

--| abbrev EuclideanSpace.projₗ.{u_1, u_3} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜] (i : ι) :
--|    EuclideanSpace 𝕜 ι →ₗ[𝕜] 𝕜
--|   The projection on the `i`-th coordinate of `EuclideanSpace 𝕜 ι`, as a linear map.
-- total

--| abbrev EuclideanSpace.proj.{u_1, u_3} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜] (i : ι) :
--|    StrongDual 𝕜 (EuclideanSpace 𝕜 ι)
--|   The projection on the `i`-th coordinate of `EuclideanSpace 𝕜 ι`, as a continuous linear map.
-- total

--| abbrev EuclideanSpace.single.{u_1, u_3} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜]
--|    [DecidableEq ι] (i : ι) (a : 𝕜) : EuclideanSpace 𝕜 ι
--|   The vector given in Euclidean space by being `a : 𝕜` at coordinate `i : ι` and `0 : 𝕜` at all
--|   other coordinates.
-- total

--| abbrev EuclideanSpace.sumEquivProd.{u_7, u_8, u_9} {𝕜 : Type u_7} [RCLike 𝕜] {ι : Type u_8}
--|    {κ : Type u_9} [Fintype ι] [Fintype κ] :
--|    EuclideanSpace 𝕜 (ι ⊕ κ) ≃L[𝕜] EuclideanSpace 𝕜 ι × EuclideanSpace 𝕜 κ
--|   The canonical linear homeomorphism between `EuclideanSpace 𝕜 (ι ⊕ κ)` and `EuclideanSpace 𝕜 ι
--|   × EuclideanSpace 𝕜 κ`.
--|
--|   See `PiLp.sumPiLpEquivProdLpPiLp` for the isometry version, where the RHS is equipped with the
--|   Euclidean norm rather than the supremum norm.
-- total

--| abbrev EuclideanSpace.finAddEquivProd.{u_7} {𝕜 : Type u_7} [RCLike 𝕜] {n m : ℕ} :
--|    EuclideanSpace 𝕜 (Fin (n + m)) ≃L[𝕜]
--|      EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)
--|   The canonical linear homeomorphism between `EuclideanSpace 𝕜 (Fin (n + m))` and
--|   `EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m)`.
-- total

--| instance OrthonormalBasis.instFunLike.{u_1, u_3, u_4} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] :
--|    FunLike (OrthonormalBasis ι 𝕜 E) ι E

--| def OrthonormalBasis.toBasis.{u_1, u_3, u_4} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
--|    (b : OrthonormalBasis ι 𝕜 E) : Module.Basis ι 𝕜 E
--|   The `Basis ι 𝕜 E` underlying the `OrthonormalBasis`
-- total

--| def OrthonormalBasis.map.{u_1, u_3, u_4, u_7} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
--|    {G : Type u_7} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
--|    (b : OrthonormalBasis ι 𝕜 E) (L : E ≃ₗᵢ[𝕜] G) : OrthonormalBasis ι 𝕜 G
--|   Mapping an orthonormal basis along a `LinearIsometryEquiv`.
-- total

--| def Module.Basis.toOrthonormalBasis.{u_1, u_3, u_4} {ι : Type u_1} {𝕜 : Type u_3}
--|    [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
--|    (v : Module.Basis ι 𝕜 E) (hv : Orthonormal 𝕜 ⇑v) : OrthonormalBasis ι 𝕜 E
--|   A basis that is orthonormal is an orthonormal basis.
-- total

--| def OrthonormalBasis.singleton.{u_7, u_8} (ι : Type u_7) (𝕜 : Type u_8) [Unique ι]
--|    [RCLike 𝕜] : OrthonormalBasis ι 𝕜 𝕜
--|   `OrthonormalBasis.singleton ι 𝕜` is the orthonormal basis sending the unique element of `ι` to
--|   `1 : 𝕜`.
-- total

--| def Pi.orthonormalBasis.{u_7, u_8, u_9, u_10} {η : Type u_7} [Fintype η]
--|    {ι : η → Type u_8} [(i : η) → Fintype (ι i)] {𝕜 : Type u_9} [RCLike 𝕜]
--|    {E : η → Type u_10} [(i : η) → NormedAddCommGroup (E i)]
--|    [(i : η) → InnerProductSpace 𝕜 (E i)]
--|    (B : (i : η) → OrthonormalBasis (ι i) 𝕜 (E i)) :
--|    OrthonormalBasis ((i : η) × ι i) 𝕜 (PiLp 2 E)
--|   `Pi.orthonormalBasis (B : ∀ i, OrthonormalBasis (ι i) 𝕜 (E i))` is the `Σ i, ι i`-indexed
--|   orthonormal basis on `Π i, E i` given by `B i` on each component.
-- total

--| def OrthonormalBasis.mk.{u_1, u_3, u_4} {ι : Type u_1} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
--|    {v : ι → E} (hon : Orthonormal 𝕜 v) (hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range v)) :
--|    OrthonormalBasis ι 𝕜 E
--|   A finite orthonormal set that spans is an orthonormal basis
-- total

--| def OrthonormalBasis.span.{u_2, u_3, u_4} {ι' : Type u_2} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [DecidableEq E]
--|    {v' : ι' → E} (h : Orthonormal 𝕜 v') (s : Finset ι') :
--|    OrthonormalBasis (↥s) 𝕜 ↥(Submodule.span 𝕜 ↑(Finset.image v' s))
--|   Any finite subset of an orthonormal family is an `OrthonormalBasis` for its span.
-- total

--| def OrthonormalBasis.mkOfOrthogonalEqBot.{u_1, u_3, u_4} {ι : Type u_1} {𝕜 : Type u_3}
--|    [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
--|    {v : ι → E} (hon : Orthonormal 𝕜 v) (hsp : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥) :
--|    OrthonormalBasis ι 𝕜 E
--|   A finite orthonormal family of vectors whose span has trivial orthogonal complement is an
--|   orthonormal basis.
-- total

--| def OrthonormalBasis.reindex.{u_1, u_2, u_3, u_4} {ι : Type u_1} {ι' : Type u_2}
--|    {𝕜 : Type u_3} [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] [Fintype ι'] (b : OrthonormalBasis ι 𝕜 E)
--|    (e : ι ≃ ι') : OrthonormalBasis ι' 𝕜 E
--|   `b.reindex (e : ι ≃ ι')` is an `OrthonormalBasis` indexed by `ι'`
-- total

--| def EuclideanSpace.basisFun.{u_1, u_3} (ι : Type u_1) (𝕜 : Type u_3) [RCLike 𝕜]
--|    [Fintype ι] : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)
--|   The basis `Pi.basisFun`, bundled as an orthonormal basis of `EuclideanSpace 𝕜 ι`.
-- total

--| def OrthonormalBasis.equiv.{u_1, u_2, u_3, u_4, u_7} {ι : Type u_1} {ι' : Type u_2}
--|    {𝕜 : Type u_3} [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] {E' : Type u_7} [Fintype ι']
--|    [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] (b : OrthonormalBasis ι 𝕜 E)
--|    (b' : OrthonormalBasis ι' 𝕜 E') (e : ι ≃ ι') : E ≃ₗᵢ[𝕜] E'
--|   The `LinearIsometryEquiv` which maps an orthonormal basis to another. This is a convenience
--|   wrapper around `Orthonormal.equiv`.
-- total

--| def Complex.orthonormalBasisOneI : OrthonormalBasis (Fin 2) ℝ ℂ
--|   `![1, I]` is an orthonormal basis for `ℂ` considered as a real inner product space.
-- total

--| def Complex.isometryOfOrthonormal.{u_5} {F : Type u_5} [NormedAddCommGroup F]
--|    [InnerProductSpace ℝ F] (v : OrthonormalBasis (Fin 2) ℝ F) : ℂ ≃ₗᵢ[ℝ] F
--|   The isometry between `ℂ` and a two-dimensional real inner product space given by a basis.
-- total

--| def DirectSum.IsInternal.collectedOrthonormalBasis.{u_1, u_3, u_4, u_7} {ι : Type u_1}
--|    {𝕜 : Type u_3} [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] {A : ι → Submodule 𝕜 E}
--|    (hV : OrthogonalFamily 𝕜 (fun i ↦ ↥(A i)) fun i ↦ (A i).subtypeₗᵢ) [DecidableEq ι]
--|    (hV_sum : DirectSum.IsInternal fun i ↦ A i) {α : ι → Type u_7}
--|    [(i : ι) → Fintype (α i)] (v_family : (i : ι) → OrthonormalBasis (α i) 𝕜 ↥(A i)) :
--|    OrthonormalBasis ((i : ι) × α i) 𝕜 E
--|   Given an internal direct sum decomposition of a module `M`, and an orthonormal basis for each
--|   of the components of the direct sum, the disjoint union of these orthonormal bases is an
--|   orthonormal basis for `M`.
-- total

--| def stdOrthonormalBasis.{u_7, u_8} (𝕜 : Type u_7) [RCLike 𝕜] (E : Type u_8)
--|    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
--|    OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E
--|   A finite-dimensional `InnerProductSpace` has an orthonormal basis.
-- total

--| def DirectSum.IsInternal.sigmaOrthonormalBasisIndexEquiv.{u_7, u_8, u_9} {ι : Type u_7}
--|    {𝕜 : Type u_8} [RCLike 𝕜] {E : Type u_9} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] [FiniteDimensional 𝕜 E] {n : ℕ}
--|    (hn : Module.finrank 𝕜 E = n) [DecidableEq ι] {V : ι → Submodule 𝕜 E}
--|    (hV : DirectSum.IsInternal V)
--|    (hV' : OrthogonalFamily 𝕜 (fun i ↦ ↥(V i)) fun i ↦ (V i).subtypeₗᵢ) :
--|    (i : ι) × Fin (Module.finrank 𝕜 ↥(V i)) ≃ Fin n
--|   Exhibit a bijection between `Fin n` and the index set of a certain basis of an `n`-dimensional
--|   inner product space `E`.  This should not be accessed directly, but only via the subsequent
--|   API.
-- skip: implementation detail of `subordinateOrthonormalBasis` ("should not be accessed directly")

--| def DirectSum.IsInternal.subordinateOrthonormalBasis.{u_7, u_8, u_9} {ι : Type u_7}
--|    {𝕜 : Type u_8} [RCLike 𝕜] {E : Type u_9} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] [FiniteDimensional 𝕜 E] {n : ℕ}
--|    (hn : Module.finrank 𝕜 E = n) [DecidableEq ι] {V : ι → Submodule 𝕜 E}
--|    (hV : DirectSum.IsInternal V)
--|    (hV' : OrthogonalFamily 𝕜 (fun i ↦ ↥(V i)) fun i ↦ (V i).subtypeₗᵢ) :
--|    OrthonormalBasis (Fin n) 𝕜 E
--|   An `n`-dimensional `InnerProductSpace` equipped with a decomposition as an internal direct sum
--|   has an orthonormal basis indexed by `Fin n` and subordinate to that direct sum.
-- total

--| def DirectSum.IsInternal.subordinateOrthonormalBasisIndex.{u_7, u_8, u_9} {ι : Type u_7}
--|    {𝕜 : Type u_8} [RCLike 𝕜] {E : Type u_9} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] [FiniteDimensional 𝕜 E] {n : ℕ}
--|    (hn : Module.finrank 𝕜 E = n) [DecidableEq ι] {V : ι → Submodule 𝕜 E}
--|    (hV : DirectSum.IsInternal V) (a : Fin n)
--|    (hV' : OrthogonalFamily 𝕜 (fun i ↦ ↥(V i)) fun i ↦ (V i).subtypeₗᵢ) : ι
--|   An `n`-dimensional `InnerProductSpace` equipped with a decomposition as an internal direct sum
--|   has an orthonormal basis indexed by `Fin n` and subordinate to that direct sum. This function
--|   provides the mapping by which it is subordinate.
-- total

--| def OrthonormalBasis.fromOrthogonalSpanSingleton.{u_3, u_4} {𝕜 : Type u_3} [RCLike 𝕜]
--|    {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (n : ℕ)
--|    [Fact (Module.finrank 𝕜 E = n + 1)] {v : E} (hv : v ≠ 0) :
--|    OrthonormalBasis (Fin n) 𝕜 ↥(𝕜 ∙ v)ᗮ
--|   Given a natural number `n` one less than the `finrank` of a finite-dimensional inner product
--|   space, there exists an isometry from the orthogonal complement of a nonzero singleton to
--|   `EuclideanSpace 𝕜 (Fin n)`.
-- total

--| def LinearIsometry.extend.{u_3, u_7} {𝕜 : Type u_3} [RCLike 𝕜] {V : Type u_7}
--|    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
--|    {S : Submodule 𝕜 V} (L : ↥S →ₗᵢ[𝕜] V) : V →ₗᵢ[𝕜] V
--|   Let `S` be a subspace of a finite-dimensional complex inner product space `V`.  A linear
--|   isometry mapping `S` into `V` can be extended to a full isometry of `V`.
--|
--|   TODO:  The case when `S` is a finite-dimensional subspace of an infinite-dimensional `V`.
-- total

--| abbrev Matrix.toEuclideanLin.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7}
--|    {n : Type u_8} [Fintype n] [DecidableEq n] :
--|    Matrix m n 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m
--|   A shorthand for `Matrix.toLpLin 2 2`.
-- total

--| def FiniteDimensional.orthonormalBasisSingleton.{u_1, u_3, u_4} (ι : Type u_1)
--|    (𝕜 : Type u_3) [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E]
--|    [InnerProductSpace 𝕜 E] [Fintype ι] [Unique ι] (h : Module.finrank 𝕜 E = 1) (v : E)
--|    (hv : ‖v‖ = 1) : OrthonormalBasis ι 𝕜 E
--|   In an inner product space with dimension 1, a set `{v}` is an orthonormal basis for `‖v‖ = 1`.
-- total

/-! ## Tags of operations not declared in this module -/
