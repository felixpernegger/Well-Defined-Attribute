module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import all Mathlib.InformationTheory.KullbackLeibler.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Tilted
public import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.Prod
public import WellDefinedMathlib.Mathlib.Probability.Kernel.WithDensity

/-!
# Well-definedness tags for `Mathlib.InformationTheory.KullbackLeibler.Basic`

Mirror of `Mathlib.InformationTheory.KullbackLeibler.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.InformationTheory.KullbackLeibler.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def InformationTheory.klDiv.{u_2} {α : Type u_2} {mα : MeasurableSpace α}
--|    (μ ν : MeasureTheory.Measure α) : ENNReal
--|   Kullback-Leibler divergence between two measures.
-- Questionable: the documented `∞` (not `μ ≪ ν`, or `llr` not integrable)
-- is the honest value, but the correction `ν.real univ - μ.real univ` is the junk `toReal ∞ = 0`
-- for infinite measures; the module only extends the divergence "to finite measures".
declare_well_defined {α : Type*} {mα : MeasurableSpace α} (μ ν : MeasureTheory.Measure α) :
  InformationTheory.klDiv μ ν if
    [MeasureTheory.IsFiniteMeasure μ, MeasureTheory.IsFiniteMeasure ν] by
  all_goals first
    | infer_instance
    | exact MeasureTheory.measure_ne_top μ _
    | exact MeasureTheory.measure_ne_top ν _
    | exact InformationTheory.integral_llr_add_sub_measure_univ_nonneg ‹_ ∧ _›.1 ‹_ ∧ _›.2

/-! ## Tags of operations not declared in this module -/
