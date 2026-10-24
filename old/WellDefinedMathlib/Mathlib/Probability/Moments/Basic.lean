import Mathlib.Probability.Moments.Basic
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.CompProd
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.Basic`

Mirror of `Mathlib.Probability.Moments.Basic` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Probability.Moments.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ProbabilityTheory.moment.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (p : ℕ) (μ : MeasureTheory.Measure Ω) : ℝ
--|   Moment of a real random variable, `μ[X ^ p]`.
-- Bochner junk `0` if `X ^ p` is not integrable.
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (p : ℕ)
    (μ : MeasureTheory.Measure Ω) :
  ProbabilityTheory.moment X p μ if MeasureTheory.Integrable (X ^ p) μ

--| def ProbabilityTheory.centralMoment.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω}
--|    (X : Ω → ℝ) (p : ℕ) (μ : MeasureTheory.Measure Ω) : ℝ
--|   Central moment of a real random variable, `μ[(X - μ[X]) ^ p]`.
-- Bochner junk `0` if `X` (for the mean) or `(X - μ[X]) ^ p` is not integrable.
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (p : ℕ)
    (μ : MeasureTheory.Measure Ω) :
  ProbabilityTheory.centralMoment X p μ if [MeasureTheory.Integrable X μ,
    MeasureTheory.Integrable (fun ω => (X ω - MeasureTheory.integral μ X) ^ p) μ]

--| def ProbabilityTheory.mgf.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) (t : ℝ) : ℝ
--|   Moment-generating function of a real random variable `X`: `fun t => μ[exp(t*X)]`.
-- Bochner junk `0` if `exp (t * X)` is not integrable (`mgf_undef`).
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω)
    (t : ℝ) :
  ProbabilityTheory.mgf X μ t if MeasureTheory.Integrable (fun ω => Real.exp (t * X ω)) μ

--| def ProbabilityTheory.cgf.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) (t : ℝ) : ℝ
--|   Cumulant-generating function of a real random variable `X`: `fun t => log μ[exp(t*X)]`.
-- `log` of the `mgf`: junk `0` if the `mgf` is the Bochner junk (`cgf_undef`) or `0`
-- (`μ = 0`, `cgf_zero_measure`).
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω)
    (t : ℝ) :
  ProbabilityTheory.cgf X μ t if
  [MeasureTheory.Integrable (fun ω => Real.exp (t * X ω)) μ, μ ≠ 0]

/-! ## Tags of operations not declared in this module -/
