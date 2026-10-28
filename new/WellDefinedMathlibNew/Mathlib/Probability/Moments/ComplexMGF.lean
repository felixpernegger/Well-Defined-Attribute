import Mathlib.Probability.Moments.ComplexMGF
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.CircleIntegral
import WellDefinedMathlibNew.Mathlib.Probability.Moments.Basic
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.ComplexMGF`

Mirror of `Mathlib.Probability.Moments.ComplexMGF` (see `new/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Probability.Moments.ComplexMGF`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ProbabilityTheory.complexMGF.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) (z : ℂ) : ℂ
--|   Complex extension of the moment-generating function.
-- Bochner junk `0` if `cexp (z * X)` is not integrable (`complexMGF_undef`), as `mgf`.
declare_well_defined trusted {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω)
    (z : ℂ) :
  ProbabilityTheory.complexMGF X μ z if
  MeasureTheory.Integrable (fun ω => Complex.exp (z * (X ω : ℂ))) μ

/-! ## Tags of operations not declared in this module -/
