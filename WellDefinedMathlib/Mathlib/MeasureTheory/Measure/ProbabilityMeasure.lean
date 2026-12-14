module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`

The tags that can first be stated in `Mathlib.MeasureTheory.Measure.ProbabilityMeasure` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.FiniteMeasure.normalize.{u_1} {Ω : Type u_1} [Nonempty Ω]
--|    {m0 : MeasurableSpace Ω} (μ : MeasureTheory.FiniteMeasure Ω) :
--|    MeasureTheory.ProbabilityMeasure Ω
--|   Normalize a finite measure so that it becomes a probability measure, i.e., divide by the total
--|   mass.
declare_well_defined {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.FiniteMeasure Ω) :
    μ.normalize if μ ≠ 0

--| def MeasureTheory.ProbabilityMeasure.map.{u_1, u_2} {Ω : Type u_1} {Ω' : Type u_2}
--|    [MeasurableSpace Ω] [MeasurableSpace Ω'] (ν : MeasureTheory.ProbabilityMeasure Ω)
--|    (f : Ω → Ω') : MeasureTheory.ProbabilityMeasure Ω'
--|   The push-forward of a probability measure by a measurable function.
-- `Measure.map` is a junk Dirac measure for non-a.e.-measurable `f`; the docstring says
-- "by a measurable function".
declare_well_defined {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν : MeasureTheory.ProbabilityMeasure Ω) (f : Ω → Ω') :
  ν.map f if AEMeasurable f (ν : MeasureTheory.Measure Ω)

/-! ## Tags of operations not declared in this module -/
