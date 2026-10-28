import Mathlib.InformationTheory.KullbackLeibler.Basic
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Measure.Tilted
import WellDefinedOldMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations
import WellDefinedOldMathlib.Mathlib.Probability.Kernel.Composition.MeasureCompProd
import WellDefinedOldMathlib.Mathlib.Probability.Kernel.Composition.Prod
import WellDefinedOldMathlib.Mathlib.Probability.Kernel.WithDensity

/-!
# Well-definedness tags for `Mathlib.InformationTheory.KullbackLeibler.Basic`

Mirror of `Mathlib.InformationTheory.KullbackLeibler.Basic` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.InformationTheory.KullbackLeibler.Basic`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def InformationTheory.klDiv.{u_2} {α : Type u_2} {mα : MeasurableSpace α}
--|    (μ ν : MeasureTheory.Measure α) : ENNReal
--|   Kullback-Leibler divergence between two measures.
-- Questionable: the documented `∞` (not `μ ≪ ν`, or `llr` not integrable)
-- is the honest value, but the correction `ν.real univ - μ.real univ` is the junk `toReal ∞ = 0`
-- for infinite measures; the module only extends the divergence "to finite measures".
declare_well_defined {α : Type*} {mα : MeasurableSpace α} (μ ν : MeasureTheory.Measure α) :
  InformationTheory.klDiv μ ν if
    [MeasureTheory.IsFiniteMeasure μ, MeasureTheory.IsFiniteMeasure ν]

/-! ## Tags of operations not declared in this module -/
