module

public import Mathlib.Probability.Density
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.Prod

/-!
# Well-definedness tags for `Mathlib.Probability.Density`

The tags that can first be stated in `Mathlib.Probability.Density` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.pdf.{u_1, u_2} {Ω : Type u_1} {E : Type u_2} [MeasurableSpace E]
--|    {x✝ : MeasurableSpace Ω} (X : Ω → E) (ℙ : MeasureTheory.Measure Ω)
--|    (μ : MeasureTheory.Measure E := by volume_tac) : E → ENNReal
--|   If `X` is a random variable, then `pdf X ℙ μ` is the Radon–Nikodym derivative of the push-
--|   forward measure of `ℙ` along `X` with respect to `μ`.
-- Questionable: `(map X ℙ).rnDeriv μ` is junk `0` without a Lebesgue decomposition
-- (`pdf_of_not_haveLebesgueDecomposition`) or for non-measurable `X` (`map` is `0`); without
-- `map X ℙ ≪ μ` it is only the density of the absolutely continuous part. Tagged `HasPDF`.
declare_well_defined {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (X : Ω → E)
    (ℙ : MeasureTheory.Measure Ω) (μ : MeasureTheory.Measure E) :
  MeasureTheory.pdf X ℙ μ if MeasureTheory.HasPDF X ℙ μ by
  · have := h_wd
    exact MeasureTheory.HasPDF.aemeasurable X ℙ μ
  · have := h_wd
    infer_instance

/-! ## Tags of operations not declared in this module -/
