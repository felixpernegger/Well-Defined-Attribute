module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Determinant
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.AEEqFun
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import WellDefinedMathlib.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.LpSpace.Basic`

Mirror of `Mathlib.MeasureTheory.Function.LpSpace.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Function.LpSpace.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.Lp.{u_6, u_7} {α : Type u_7} (E : Type u_6) {m : MeasurableSpace α}
--|    [NormedAddCommGroup E] (p : ENNReal)
--|    (μ : MeasureTheory.Measure α := by volume_tac) : AddSubgroup (α →ₘ[μ] E)
--|   Lp space
-- `p = 0` gives `L⁰`, as the convention kept for `eLpNorm`.
-- total

--| def MeasureTheory.MemLp.toLp.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] (f : α → E) (h_mem_ℒp : MeasureTheory.MemLp f p μ) :
--|    ↥(MeasureTheory.Lp E p μ)
--|   make an element of Lp from a function verifying `MemLp`
-- total

--| instance MeasureTheory.Lp.instCoeFun.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] : CoeFun ↥(MeasureTheory.Lp E p μ) fun x ↦ α → E

--| instance MeasureTheory.Lp.instNorm.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] : Norm ↥(MeasureTheory.Lp E p μ)

--| instance MeasureTheory.Lp.instNNNorm.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] : NNNorm ↥(MeasureTheory.Lp E p μ)

--| instance MeasureTheory.Lp.instDist.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] : Dist ↥(MeasureTheory.Lp E p μ)

--| instance MeasureTheory.Lp.instEDist.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] : EDist ↥(MeasureTheory.Lp E p μ)

--| instance MeasureTheory.Lp.instAddCommGroup.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] : AddCommGroup ↥(MeasureTheory.Lp E p μ)

--| instance MeasureTheory.Lp.instNormedAddCommGroup.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] [hp : Fact (1 ≤ p)] :
--|    NormedAddCommGroup ↥(MeasureTheory.Lp E p μ)

--| def MeasureTheory.Lp.LpSubmodule.{u_1, u_2, u_4} {α : Type u_1} (𝕜 : Type u_2)
--|    (E : Type u_4) {m : MeasurableSpace α} (p : ENNReal) (μ : MeasureTheory.Measure α)
--|    [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
--|    Submodule 𝕜 (α →ₘ[μ] E)
--|   The `𝕜`-submodule of elements of `α →ₘ[μ] E` whose `Lp` norm is finite.  This is `Lp E p μ`,
--|   with extra structure.
-- total

--| instance MeasureTheory.Lp.instModule.{u_1, u_2, u_4} {α : Type u_1} {𝕜 : Type u_2}
--|    {E : Type u_4} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
--|    Module 𝕜 ↥(MeasureTheory.Lp E p μ)

--| instance MeasureTheory.Lp.instNormedSpace.{u_1, u_4, u_6} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] {𝕜 : Type u_6} [NormedField 𝕜] [NormedSpace 𝕜 E]
--|    [Fact (1 ≤ p)] : NormedSpace 𝕜 ↥(MeasureTheory.Lp E p μ)

--| def MeasureTheory.Lp.compMeasurePreserving.{u_1, u_4, u_7} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] {β : Type u_7} [MeasurableSpace β]
--|    {μb : MeasureTheory.Measure β} (f : α → β)
--|    (hf : MeasureTheory.MeasurePreserving f μ μb) :
--|    ↥(MeasureTheory.Lp E p μb) →+ ↥(MeasureTheory.Lp E p μ)
--|   Composition of an `L^p` function with a measure-preserving function is an `L^p` function.
-- total

--| def MeasureTheory.Lp.compMeasurePreservingₗ.{u_1, u_4, u_7, u_8} {α : Type u_1}
--|    {E : Type u_4} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] {β : Type u_7} [MeasurableSpace β]
--|    {μb : MeasureTheory.Measure β} (𝕜 : Type u_8) [NormedRing 𝕜] [Module 𝕜 E]
--|    [IsBoundedSMul 𝕜 E] (f : α → β) (hf : MeasureTheory.MeasurePreserving f μ μb) :
--|    ↥(MeasureTheory.Lp E p μb) →ₗ[𝕜] ↥(MeasureTheory.Lp E p μ)
--|   `MeasureTheory.Lp.compMeasurePreserving` as a linear map.
-- total

--| def MeasureTheory.Lp.compMeasurePreservingₗᵢ.{u_1, u_4, u_7, u_8} {α : Type u_1}
--|    {E : Type u_4} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] {β : Type u_7} [MeasurableSpace β]
--|    {μb : MeasureTheory.Measure β} (𝕜 : Type u_8) [NormedRing 𝕜] [Module 𝕜 E]
--|    [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)] (f : α → β)
--|    (hf : MeasureTheory.MeasurePreserving f μ μb) :
--|    ↥(MeasureTheory.Lp E p μb) →ₗᵢ[𝕜] ↥(MeasureTheory.Lp E p μ)
--|   `MeasureTheory.Lp.compMeasurePreserving` as a linear isometry.
-- total

--| def LipschitzWith.compLp.{u_1, u_4, u_5} {α : Type u_1} {E : Type u_4} {F : Type u_5}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] [NormedAddCommGroup F] {g : E → F} {c : NNReal}
--|    (hg : LipschitzWith c g) (g0 : g 0 = 0) (f : ↥(MeasureTheory.Lp E p μ)) :
--|    ↥(MeasureTheory.Lp F p μ)
--|   When `g` is a Lipschitz function sending `0` to `0` and `f` is in `Lp`, then `g ∘ f` is well
--|   defined as an element of `Lp`.
-- total

--| def ContinuousLinearMap.compLp.{u_1, u_4, u_5, u_6, u_7} {α : Type u_1} {E : Type u_4}
--|    {F : Type u_5} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] [NormedAddCommGroup F] {𝕜 : Type u_6} {𝕜' : Type u_7}
--|    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜 E]
--|    [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] (L : E →SL[σ] F)
--|    (f : ↥(MeasureTheory.Lp E p μ)) : ↥(MeasureTheory.Lp F p μ)
--|   Composing `f : Lp` with `L : E →L[𝕜] F`.
-- total

--| def ContinuousLinearMap.compLpₗ.{u_1, u_4, u_5, u_6, u_7} {α : Type u_1} {E : Type u_4}
--|    {F : Type u_5} {m : MeasurableSpace α} (p : ENNReal) (μ : MeasureTheory.Measure α)
--|    [NormedAddCommGroup E] [NormedAddCommGroup F] {𝕜 : Type u_6} {𝕜' : Type u_7}
--|    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜 E]
--|    [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] (L : E →SL[σ] F) :
--|    ↥(MeasureTheory.Lp E p μ) →ₛₗ[σ] ↥(MeasureTheory.Lp F p μ)
--|   Composing `f : Lp E p μ` with `L : E →L[𝕜] F`, seen as a `𝕜`-linear map on `Lp E p μ`.
-- total

--| def ContinuousLinearMap.compLpL.{u_1, u_4, u_5, u_6, u_7} {α : Type u_1} {E : Type u_4}
--|    {F : Type u_5} {m : MeasurableSpace α} (p : ENNReal) (μ : MeasureTheory.Measure α)
--|    [NormedAddCommGroup E] [NormedAddCommGroup F] {𝕜 : Type u_6} {𝕜' : Type u_7}
--|    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜 E]
--|    [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] [Fact (1 ≤ p)]
--|    (L : E →SL[σ] F) : ↥(MeasureTheory.Lp E p μ) →SL[σ] ↥(MeasureTheory.Lp F p μ)
--|   Composing `f : Lp E p μ` with `L : E →L[𝕜] F`, seen as a continuous `𝕜`-linear map on `Lp E p
--|   μ`. See also the similar
--|   * `LinearMap.compLeft` for functions,
--|   * `ContinuousLinearMap.compLeftContinuous` for continuous functions,
--|   * `ContinuousLinearMap.compLeftContinuousBounded` for bounded continuous functions,
--|   * `ContinuousLinearMap.compLeftContinuousCompact` for continuous functions on compact spaces.
-- total

--| def ContinuousLinearMap.compLpₗ₂.{u_1, u_4, u_6, u_8, u_9} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} (p : ENNReal) (μ : MeasureTheory.Measure α)
--|    [NormedAddCommGroup E] {𝕜 : Type u_6} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
--|    {F : Type u_8} {G : Type u_9} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
--|    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (B : G →L[𝕜] E →L[𝕜] F) :
--|    G →ₗ[𝕜] ↥(MeasureTheory.Lp E p μ) →ₗ[𝕜] ↥(MeasureTheory.Lp F p μ)
--|   Given a continuous bilinear map `G → E → F`, construct the associated bilinear map `G → Lp E p
--|   μ → Lp F p μ`.
-- total

--| def ContinuousLinearMap.compLpL₂.{u_1, u_4, u_6, u_8, u_9} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} (p : ENNReal) (μ : MeasureTheory.Measure α)
--|    [NormedAddCommGroup E] {𝕜 : Type u_6} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
--|    {F : Type u_8} {G : Type u_9} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
--|    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Fact (1 ≤ p)] (B : G →L[𝕜] E →L[𝕜] F) :
--|    G →L[𝕜] ↥(MeasureTheory.Lp E p μ) →L[𝕜] ↥(MeasureTheory.Lp F p μ)
--|   Given a continuous bilinear map `G → E → F`, construct the associated continuous bilinear map
--|   `G → Lp E p μ → Lp F p μ`.
-- total

--| def MeasureTheory.Lp.LpToLpOfMeasureLeSMul.{u_1, u_4} {α : Type u_1} {E : Type u_4}
--|    {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α}
--|    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : MeasureTheory.Measure α} {c : ENNReal}
--|    [Fact (1 ≤ p)] (hc : c ≠ ⊤) (h : μ ≤ c • ν) :
--|    ↥(MeasureTheory.Lp E p ν) →L[ℝ] ↥(MeasureTheory.Lp E p μ)
--|   The canonical map from `Lᵖ ν` to `Lᵖ μ` when `μ` is bounded by a finite multiple of `ν`.
-- total

--| def MeasureTheory.Lp.posPart.{u_1} {α : Type u_1} {m : MeasurableSpace α} {p : ENNReal}
--|    {μ : MeasureTheory.Measure α} (f : ↥(MeasureTheory.Lp ℝ p μ)) :
--|    ↥(MeasureTheory.Lp ℝ p μ)
--|   Positive part of a function in `L^p`.
-- total

--| def MeasureTheory.Lp.negPart.{u_1} {α : Type u_1} {m : MeasurableSpace α} {p : ENNReal}
--|    {μ : MeasureTheory.Measure α} (f : ↥(MeasureTheory.Lp ℝ p μ)) :
--|    ↥(MeasureTheory.Lp ℝ p μ)
--|   Negative part of a function in `L^p`.
-- total

--| instance MeasureTheory.Lp.instStarSubtypeAEEqFunMemAddSubgroup.{u_1, u_6} {α : Type u_1}
--|    {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {R : Type u_6}
--|    [NormedAddCommGroup R] [StarAddMonoid R] [NormedStarGroup R] {p : ENNReal} :
--|    Star ↥(MeasureTheory.Lp R p μ)

--| instance MeasureTheory.Lp.instInvolutiveStarSubtypeAEEqFunMemAddSubgroup.{u_1, u_6}
--|    {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {R : Type u_6}
--|    [NormedAddCommGroup R] [StarAddMonoid R] [NormedStarGroup R] {p : ENNReal} :
--|    InvolutiveStar ↥(MeasureTheory.Lp R p μ)

/-! ## Tags of operations not declared in this module -/
