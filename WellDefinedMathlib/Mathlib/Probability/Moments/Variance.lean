module

public import Mathlib.Probability.Moments.Variance
import all Mathlib.Probability.Moments.Variance
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import WellDefinedMathlib.Mathlib.Probability.Kernel.Composition.Prod

/-!
# Well-definedness tags for `Mathlib.Probability.Moments.Variance`

Mirror of `Mathlib.Probability.Moments.Variance` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Probability.Moments.Variance`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.evariance.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) : ENNReal
--|   The `ℝ≥0∞`-valued variance of a real-valued random variable defined as the Lebesgue integral
--|   of `‖X - 𝔼[X]‖^2`.
-- Questionable: `∫⁻ ω, ‖X ω - μ[X]‖ₑ ^ 2 ∂μ` uses the Bochner junk
-- `μ[X] = 0` for non-integrable `X`. For finite `μ` and a.e. strongly measurable `X` that case has
-- the honest value `∞` (`evariance_eq_top`); otherwise (`L² \ L¹` under an infinite measure, or
-- non-measurable `X`) the value is meaningless.
-- trusted: false obligation, the body integrates `X` (needs `Integrable X μ`); deliberately not a
-- condition, see the comment above
declare_well_defined trusted {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) :
  ProbabilityTheory.evariance X μ if
    [MeasureTheory.AEStronglyMeasurable X μ, MeasureTheory.IsFiniteMeasure μ]

--| def ProbabilityTheory.variance.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
--|    (μ : MeasureTheory.Measure Ω) : ℝ
--|   The `ℝ`-valued variance of a real-valued random variable defined by applying `ENNReal.toReal`
--|   to `evariance`.
-- `(evariance X μ).toReal`: junk `0` when the variance is `∞` (`variance_of_not_memLp`), and the
-- mean `μ[X]` is the Bochner junk `0` for non-integrable `X`. `IsFiniteMeasure μ` (assumed by its
-- API, e.g. `ofReal_variance`) makes `MemLp X 2 μ` imply integrability and a finite variance.
declare_well_defined {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) :
  ProbabilityTheory.variance X μ if [MeasureTheory.MemLp X 2 μ, MeasureTheory.IsFiniteMeasure μ] by
  · exact h_wd_1.aestronglyMeasurable
  · exact lt_top_iff_ne_top.1 h_wd_1.evariance_lt_top

/-! ## Tags of operations not declared in this module -/
