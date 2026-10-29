module

public import Mathlib.Probability.Moments.CovarianceBilin
import all Mathlib.Probability.Moments.CovarianceBilin
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Moments.Basic
public import WellDefinedMathlib.Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.CovarianceBilin`

Mirror of `Mathlib.Probability.Moments.CovarianceBilin` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Moments.CovarianceBilin`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.covarianceBilin.{u_1} {E : Type u_1} [NormedAddCommGroup E]
--|    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
--|    (μ : MeasureTheory.Measure E) : E →L[ℝ] E →L[ℝ] ℝ
--|   Covariance of a measure on an inner product space, as a continuous bilinear form.
-- Questionable: as `covarianceBilinDual`, which it is built from: `0` if
-- not `MemLp id 2 μ` (`covarianceBilin_of_not_memLp`); `IsFiniteMeasure μ`, `CompleteSpace E` are
-- the hypotheses of `covarianceBilin_apply` (otherwise the centering can be the Bochner junk `0`).
declare_well_defined {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) :
  ProbabilityTheory.covarianceBilin μ if
    [MeasureTheory.MemLp id 2 μ, MeasureTheory.IsFiniteMeasure μ, CompleteSpace E]

--| def ProbabilityTheory.covarianceOperator.{u_1} {E : Type u_1} [NormedAddCommGroup E]
--|    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
--|    (μ : MeasureTheory.Measure E) : E →L[ℝ] E
--|   The covariance operator of the measure `μ`. This is the bounded operator `F : E →L[ℝ] E`
--|   associated to the continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` such that `B x y = ∫ z, ⟪x,
--|   z⟫ * ⟪y, z⟫ ∂μ` (see `covarianceOperator_inner`). Namely we have `B x y = ⟪F x, y⟫`.
--|
--|   Note that the bilinear form `B` is the _uncentered_ covariance bilinear form associated to the
--|   measure `µ`, which is not to be confused with the covariance bilinear form defined earlier in
--|   this file as `covarianceBilin μ`.
-- `0` if not `MemLp id 2 μ` (`covarianceOperator_of_not_memLp`), as
-- `uncenteredCovarianceBilinDual`. Not documented.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] (μ : MeasureTheory.Measure E) :
  ProbabilityTheory.covarianceOperator μ if MeasureTheory.MemLp id 2 μ

/-! ## Tags of operations not declared in this module -/
