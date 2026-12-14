module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.Analysis.InnerProductSpace.LinearPMap`

The tags that can first be stated in `Mathlib.Analysis.InnerProductSpace.LinearPMap` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

--| def LinearPMap.adjoint.{u_1, u_2, u_3} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
--|    [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) [CompleteSpace E] : F →ₗ.[𝕜] E
--|   The adjoint operator as a partially defined linear operator, denoted as `T†`.
-- (The `Star (E →ₗ.[𝕜] E)` instance is `star A = A.adjoint`, so it is backed by this definition.)
declare_well_defined {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E] (T : E →ₗ.[𝕜] F) :
    LinearPMap.adjoint T if Dense (T.domain : Set E)

/-! ## Tags of operations not declared in this module -/
