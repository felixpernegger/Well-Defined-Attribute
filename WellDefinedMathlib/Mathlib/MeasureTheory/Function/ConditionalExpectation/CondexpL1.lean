module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Trace
public import WellDefinedMathlib.Mathlib.LinearAlgebra.UnitaryGroup
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1`

The tags that can first be stated in
`Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.condExpIndL1.{u_1, u_4} {α : Type u_1} {G : Type u_4}
--|    [NormedAddCommGroup G] [NormedSpace ℝ G] {m m0 : MeasurableSpace α} (hm : m ≤ m0)
--|    (μ : MeasureTheory.Measure α) (s : Set α) [MeasureTheory.SigmaFinite (μ.trim hm)]
--|    (x : G) : ↥(MeasureTheory.Lp G 1 μ)
--|   Conditional expectation of the indicator of a set, as a function in L1. Its value for sets
--|   which are not both measurable and of finite measure is not used: we set it to 0.
-- Documented junk `0` ("not used") unless `s` is measurable of finite measure
-- (`condExpIndL1_of_not_measurableSet`, `condExpIndL1_of_measure_eq_top`).
declare_well_defined {α G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m m0 : MeasurableSpace α} (hm : m ≤ m0) (μ : MeasureTheory.Measure α)
    [MeasureTheory.SigmaFinite (μ.trim hm)] (s : Set α) (x : G) :
  MeasureTheory.condExpIndL1 hm μ s x if [MeasurableSet s, μ s ≠ ⊤]

--| def MeasureTheory.condExpInd.{u_1, u_4} {α : Type u_1} (G : Type u_4)
--|    [NormedAddCommGroup G] [NormedSpace ℝ G] {m m0 : MeasurableSpace α} (hm : m ≤ m0)
--|    (μ : MeasureTheory.Measure α) [MeasureTheory.SigmaFinite (μ.trim hm)] (s : Set α) :
--|    G →L[ℝ] ↥(MeasureTheory.Lp G 1 μ)
--|   Conditional expectation of the indicator of a set, as a linear map from `G` to L1.
-- `condExpIndL1` as a linear map: `0` unless `s` is measurable of finite measure.
declare_well_defined {α G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m m0 : MeasurableSpace α} (hm : m ≤ m0) (μ : MeasureTheory.Measure α)
    [MeasureTheory.SigmaFinite (μ.trim hm)] (s : Set α) (x : G) :
  MeasureTheory.condExpInd G hm μ s x if [MeasurableSet s, μ s ≠ ⊤]

--| def MeasureTheory.condExpL1.{u_1, u_3} {α : Type u_1} {F' : Type u_3}
--|    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {m m0 : MeasurableSpace α} (hm : m ≤ m0)
--|    (μ : MeasureTheory.Measure α) [MeasureTheory.SigmaFinite (μ.trim hm)] (f : α → F') :
--|    ↥(MeasureTheory.Lp F' 1 μ)
--|   Conditional expectation of a function, in L1. Its value is 0 if the function is not
--|   integrable. The function-valued `condExp` should be used instead in most cases.
-- Documented `0` for non-integrable `f` (`condExpL1_undef`); also `0` (via `setToFun`) when
-- `L¹` is not complete, as for the Bochner integral.
declare_well_defined {α F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {m m0 : MeasurableSpace α} (hm : m ≤ m0) (μ : MeasureTheory.Measure α)
    [MeasureTheory.SigmaFinite (μ.trim hm)] (f : α → F') :
  MeasureTheory.condExpL1 hm μ f if [CompleteSpace F', MeasureTheory.Integrable f μ] by
  · have := h_wd_1
    infer_instance

/-! ## Tags of operations not declared in this module -/
