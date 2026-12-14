module

public import Mathlib.Probability.Moments.ComplexMGF
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Mathlib.Probability.Moments.Basic

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.ComplexMGF`

The tags that can first be stated in `Mathlib.Probability.Moments.ComplexMGF` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.complexMGF.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) (z : ℂ) : ℂ
--|   Complex extension of the moment-generating function.
-- Bochner junk `0` if `cexp (z * X)` is not integrable (`complexMGF_undef`), as `mgf`.
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω)
    (z : ℂ) :
  ProbabilityTheory.complexMGF X μ z if
  MeasureTheory.Integrable (fun ω => Complex.exp (z * (X ω : ℂ))) μ by
  · infer_instance

/-! ## Tags of operations not declared in this module -/
