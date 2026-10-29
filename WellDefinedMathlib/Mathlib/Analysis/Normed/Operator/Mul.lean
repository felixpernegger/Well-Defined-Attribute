module

public import Mathlib.Analysis.Normed.Operator.Mul
import all Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Basis.VectorSpace
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Normed.Operator.Mul`

Mirror of `Mathlib.Analysis.Normed.Operator.Mul` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Normed.Operator.Mul`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ContinuousLinearMap.mul.{u_1, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    (R : Type u_3) [NonUnitalSeminormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R]
--|    [SMulCommClass 𝕜 R R] : R →L[𝕜] R →L[𝕜] R
--|   Multiplication in a non-unital normed algebra as a continuous bilinear map.
-- total

--| def NonUnitalAlgHom.Lmul.{u_1, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    (R : Type u_3) [NonUnitalSeminormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R]
--|    [SMulCommClass 𝕜 R R] : R →ₙₐ[𝕜] R →L[𝕜] R
--|   Multiplication on the left in a non-unital normed algebra `R` as a non-unital algebra
--|   homomorphism into the algebra of *continuous* linear maps. This is the left regular
--|   representation of `A` acting on itself.
--|
--|   This has more algebraic structure than `ContinuousLinearMap.mul`, but there is no longer
--|   continuity bundled in the first coordinate.  An alternative viewpoint is that this upgrades
--|   `NonUnitalAlgHom.lmul` from a homomorphism into linear maps to a homomorphism into
--|   *continuous* linear maps.
-- total

--| def ContinuousLinearMap.mulLeftRight.{u_1, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    (R : Type u_3) [NonUnitalSeminormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R]
--|    [SMulCommClass 𝕜 R R] : R →L[𝕜] R →L[𝕜] R →L[𝕜] R
--|   Simultaneous left- and right-multiplication in a non-unital normed algebra, considered as a
--|   continuous trilinear map. This is akin to its non-continuous version `LinearMap.mulLeftRight`,
--|   but there is a minor difference: `LinearMap.mulLeftRight` is uncurried.
-- total

--| def ContinuousLinearMap.mulₗᵢ.{u_1, u_3} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
--|    (R : Type u_3) [NonUnitalSeminormedRing R] [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R]
--|    [SMulCommClass 𝕜 R R] [RegularNormedAlgebra 𝕜 R] : R →ₗᵢ[𝕜] R →L[𝕜] R
--|   Multiplication in a normed algebra as a linear isometry to the space of continuous linear
--|   maps.
-- total

--| def ContinuousLinearMap.toSpanSingletonLIE.{u_1, u_2} (𝕜 : Type u_1) (E : Type u_2)
--|    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
--|    E ≃ₗᵢ[𝕜] 𝕜 →L[𝕜] E
--|   If `M` is a normed space over `𝕜`, then the space of maps `𝕜 →L[𝕜] M` is linearly
--|   isometrically equivalent to `M`.
-- total

--| def ContinuousLinearMap.ring_lmap_equiv_selfₗ.{u_1, u_2, u_3} (R : Type u_1)
--|    (S : Type u_2) (M : Type u_3) [Semiring R] [Semiring S] [AddCommMonoid M]
--|    [Module R M] [Module S M] [SMulCommClass R S M] [TopologicalSpace M]
--|    [ContinuousAdd M] [ContinuousConstSMul S M] [TopologicalSpace R]
--|    [ContinuousSMul R M] : M ≃ₗ[S] R →L[R] M
--|   **Alias** of `ContinuousLinearMap.toSpanSingletonLE`.
-- total

--| def ContinuousLinearMap.ring_lmap_equiv_self.{u_1, u_2} (𝕜 : Type u_1) (E : Type u_2)
--|    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
--|    E ≃ₗᵢ[𝕜] 𝕜 →L[𝕜] E
--|   **Alias** of `ContinuousLinearMap.toSpanSingletonLIE`.
--|
--|   ---
--|
--|   If `M` is a normed space over `𝕜`, then the space of maps `𝕜 →L[𝕜] M` is linearly
--|   isometrically equivalent to `M`.
-- total

--| def ContinuousLinearMap.lsmul.{u_1, u_2, u_3} (𝕜 : Type u_1) {E : Type u_2}
--|    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
--|    (R : Type u_3) [SeminormedRing R] [NormedAlgebra 𝕜 R] [Module R E]
--|    [IsBoundedSMul R E] [IsScalarTower 𝕜 R E] : R →L[𝕜] E →L[𝕜] E
--|   Scalar multiplication as a continuous bilinear map.
-- total

/-! ## Tags of operations not declared in this module -/
