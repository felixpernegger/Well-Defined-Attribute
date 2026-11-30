module

public import Mathlib.Probability.CondVar
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Operations
public import WellDefinedMathlib.Mathlib.Probability.Moments.Variance

/-!
# Well-definedness tags for `Mathlib.Probability.CondVar`

Mirror of `Mathlib.Probability.CondVar` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Probability.CondVar`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.condVar.{u_1} {Ω : Type u_1} {m₀ : MeasurableSpace Ω}
--|    (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) : Ω → ℝ
--|   Conditional variance of a real-valued random variable. It is defined as `0` if any one of the
--|   following conditions is true:
--|   - `m` is not a sub-σ-algebra of `m₀`,
--|   - `μ` is not σ-finite with respect to `m`,
--|   - `X - μ[X | m]` is not square-integrable.
-- Documented junk `0` (not a sub-σ-algebra, not σ-finite, `X - μ[X | m]` not square-integrable),
-- as `condLExp`; the second condition depends on the proof of the first, hence the `∃`.
-- `Integrable X μ` is added: otherwise the inner `μ[X | m]` is the junk `0` (as `centralMoment`).
declare_well_defined {Ω : Type*} {m₀ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (X : Ω → ℝ)
    (μ : @MeasureTheory.Measure Ω m₀) :
  ProbabilityTheory.condVar m X μ if
    [∃ hm : m ≤ m₀, MeasureTheory.SigmaFinite (μ.trim hm), MeasureTheory.Integrable X μ,
      MeasureTheory.Integrable (fun ω => (X ω - MeasureTheory.condExp m μ X ω) ^ 2) μ] by
  all_goals first
    | infer_instance
    | exact h_wd_3
    | exact Filter.Eventually.of_forall fun _ => ⟨inferInstance, h_wd_1, h_wd_2⟩

/-! ## Tags of operations not declared in this module -/
