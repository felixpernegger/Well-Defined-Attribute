module

public import Mathlib.Probability.Moments.Basic
import all Mathlib.Probability.Moments.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Density
public import WellDefinedMathlib.Mathlib.Probability.Moments.Variance

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.Basic`

Mirror of `Mathlib.Probability.Moments.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Probability.Moments.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.moment.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (p : ℕ) (μ : MeasureTheory.Measure Ω) : ℝ
--|   Moment of a real random variable, `μ[X ^ p]`.
-- Bochner junk `0` if `X ^ p` is not integrable.
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (p : ℕ)
    (μ : MeasureTheory.Measure Ω) :
  ProbabilityTheory.moment X p μ if MeasureTheory.Integrable (X ^ p) μ by
  · infer_instance

--| def ProbabilityTheory.centralMoment.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω}
--|    (X : Ω → ℝ) (p : ℕ) (μ : MeasureTheory.Measure Ω) : ℝ
--|   Central moment of a real random variable, `μ[(X - μ[X]) ^ p]`.
-- Bochner junk `0` if `X` (for the mean) or `(X - μ[X]) ^ p` is not integrable.
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (p : ℕ)
    (μ : MeasureTheory.Measure Ω) :
  ProbabilityTheory.centralMoment X p μ if [MeasureTheory.Integrable X μ,
    MeasureTheory.Integrable (fun ω => (X ω - MeasureTheory.integral μ X) ^ p) μ] by
  all_goals first
    | infer_instance
    | exact Filter.Eventually.of_forall fun _ => ⟨inferInstance, h_wd_1⟩
    | exact Filter.Eventually.of_forall fun _ => ⟨fun _ _ => inferInstance, fun _ _ => h_wd_1⟩
    | exact h_wd_2

--| def ProbabilityTheory.mgf.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) (t : ℝ) : ℝ
--|   Moment-generating function of a real random variable `X`: `fun t => μ[exp(t*X)]`.
-- Bochner junk `0` if `exp (t * X)` is not integrable (`mgf_undef`).
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω)
    (t : ℝ) :
  ProbabilityTheory.mgf X μ t if MeasureTheory.Integrable (fun ω => Real.exp (t * X ω)) μ by
  · infer_instance

--| def ProbabilityTheory.cgf.{u_1} {Ω : Type u_1} {m : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) (t : ℝ) : ℝ
--|   Cumulant-generating function of a real random variable `X`: `fun t => log μ[exp(t*X)]`.
-- `log` of the `mgf`: junk `0` if the `mgf` is the Bochner junk (`cgf_undef`) or `0`
-- (`μ = 0`, `cgf_zero_measure`).
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω)
    (t : ℝ) :
  ProbabilityTheory.cgf X μ t if
  [MeasureTheory.Integrable (fun ω => Real.exp (t * X ω)) μ, μ ≠ 0] by
  · exact ProbabilityTheory.mgf_pos' h_wd_2 h_wd_1

/-! ## Tags of operations not declared in this module -/
