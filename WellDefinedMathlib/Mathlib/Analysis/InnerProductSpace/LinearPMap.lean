module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import all Mathlib.Analysis.InnerProductSpace.LinearPMap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Well-definedness tags for `Mathlib.Analysis.InnerProductSpace.LinearPMap`

Mirror of `Mathlib.Analysis.InnerProductSpace.LinearPMap` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.InnerProductSpace.LinearPMap`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LinearPMap.IsFormalAdjoint.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2}
--|    {F : Type u_3} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) (S : F →ₗ.[𝕜] E) :
--|    Prop
--|   An operator `T` is a formal adjoint of `S` if for all `x` in the domain of `T` and `y` in the
--|   domain of `S`, we have that `⟪T x, y⟫ = ⟪x, S y⟫`.
-- total

--| def LinearPMap.adjointDomain.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) : Submodule 𝕜 F
--|   The domain of the adjoint operator.
--|
--|   This definition is needed to construct the adjoint operator and the preferred version to use
--|   is `T.adjoint.domain` instead of `T.adjointDomain`.
-- total

--| def LinearPMap.adjointDomainMkCLM.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2}
--|    {F : Type u_3} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F)
--|    (y : ↥T.adjointDomain) : StrongDual 𝕜 ↥T.domain
--|   The operator `fun x ↦ ⟪y, T x⟫` considered as a continuous linear operator from
--|   `T.adjointDomain` to `𝕜`.
-- total

--| def LinearPMap.adjointDomainMkCLMExtend.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2}
--|    {F : Type u_3} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
--|    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F)
--|    (y : ↥T.adjointDomain) : StrongDual 𝕜 E
--|   The unique continuous extension of the operator `adjointDomainMkCLM` to `E`.
-- `ContinuousLinearMap.extend` is `0` unless the embedding has dense range; the extension is
-- only unique (as documented) for a densely defined `T` (as for `adjoint`).
declare_well_defined {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) (y : T.adjointDomain) :
    LinearPMap.adjointDomainMkCLMExtend T y if Dense (T.domain : Set E)

--| def LinearPMap.adjointAux.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] {T : E →ₗ.[𝕜] F} [CompleteSpace E] (hT : Dense ↑T.domain) :
--|    ↥T.adjointDomain →ₗ[𝕜] E
--|   The adjoint as a linear map from its domain to `E`.
--|
--|   This is an auxiliary definition needed to define the adjoint operator as a `LinearPMap`
--|   without the assumption that `T.domain` is dense.
-- The proof argument guards `Dense T.domain`.
-- total

--| def LinearPMap.adjoint.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) [CompleteSpace E] : F →ₗ.[𝕜] E
--|   The adjoint operator as a partially defined linear operator, denoted as `T†`.
-- (The `Star (E →ₗ.[𝕜] E)` instance is `star A = A.adjoint`, so it is backed by this definition.)
declare_well_defined {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E] (T : E →ₗ.[𝕜] F) :
    LinearPMap.adjoint T if Dense (T.domain : Set E)

--| instance LinearPMap.instStar.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜]
--|    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] : Star (E →ₗ.[𝕜] E)

--| def Submodule.adjoint.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] (g : Submodule 𝕜 (E × F)) : Submodule 𝕜 (F × E)
--|   The adjoint of a submodule
--|
--|   Note that the adjoint is taken with respect to the L^2 inner product on `E × F`, which is
--|   defined as `WithLp 2 (E × F)`.
-- total

/-! ## Tags of operations not declared in this module -/
