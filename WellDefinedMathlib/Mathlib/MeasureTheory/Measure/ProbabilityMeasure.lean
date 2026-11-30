module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Gauge
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Affine.Isometry
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Measure.ProbabilityMeasure`

Mirror of `Mathlib.MeasureTheory.Measure.ProbabilityMeasure` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.MeasureTheory.Measure.ProbabilityMeasure`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.ProbabilityMeasure.{u_1} (Ω : Type u_1) [MeasurableSpace Ω] : Type u_1
--|   Probability measures are defined as the subtype of measures that have the property of being
--|   probability measures (i.e., their total mass is one).
-- total

--| def MeasureTheory.Measure.toProbabilityMeasure.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
--|    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] :
--|    MeasureTheory.ProbabilityMeasure Ω
--|   Type conversion from `Measure` to `ProbabilityMeasure`.
-- total

--| def MeasureTheory.ProbabilityMeasure.toMeasure.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] :
--|    MeasureTheory.ProbabilityMeasure Ω → MeasureTheory.Measure Ω
--|   Coercion from `MeasureTheory.ProbabilityMeasure Ω` to `MeasureTheory.Measure Ω`.
-- total

--| instance MeasureTheory.ProbabilityMeasure.instCoeMeasure.{u_1} {Ω : Type u_1}
--|    [MeasurableSpace Ω] :
--|    Coe (MeasureTheory.ProbabilityMeasure Ω) (MeasureTheory.Measure Ω)

--| instance MeasureTheory.ProbabilityMeasure.instFunLike.{u_1} {Ω : Type u_1}
--|    [MeasurableSpace Ω] : FunLike (MeasureTheory.ProbabilityMeasure Ω) (Set Ω) NNReal

--| def MeasureTheory.ProbabilityMeasure.toFiniteMeasure.{u_1} {Ω : Type u_1}
--|    [MeasurableSpace Ω] (μ : MeasureTheory.ProbabilityMeasure Ω) :
--|    MeasureTheory.FiniteMeasure Ω
--|   A probability measure can be interpreted as a finite measure.
-- total

--| instance MeasureTheory.ProbabilityMeasure.instMeasurableSpace.{u_1} {Ω : Type u_1}
--|    [MeasurableSpace Ω] : MeasurableSpace (MeasureTheory.ProbabilityMeasure Ω)

--| instance MeasureTheory.ProbabilityMeasure.instTopologicalSpace.{u_1} {Ω : Type u_1}
--|    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] :
--|    TopologicalSpace (MeasureTheory.ProbabilityMeasure Ω)

--| def MeasureTheory.ProbabilityMeasure.toWeakDualBCNN.{u_1} {Ω : Type u_1}
--|    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] :
--|    MeasureTheory.ProbabilityMeasure Ω →
--|      WeakDual NNReal (BoundedContinuousFunction Ω NNReal)
--|   Probability measures yield elements of the `WeakDual` of bounded continuous nonnegative
--|   functions via `MeasureTheory.FiniteMeasure.testAgainstNN`, i.e., integration.
-- total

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
