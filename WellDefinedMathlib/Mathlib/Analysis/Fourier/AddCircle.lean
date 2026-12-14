module

public import Mathlib.Analysis.Fourier.AddCircle
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Trace
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import WellDefinedMathlib.Mathlib.Topology.FiberBundle.Trivialization

/-!
# Well-definedness tags for `Mathlib.Analysis.Fourier.AddCircle`

The tags that can first be stated in `Mathlib.Analysis.Fourier.AddCircle` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def fourierCoeff.{u_1} {T : ℝ} [hT : Fact (0 < T)] {E : Type u_1} [NormedAddCommGroup E]
--|    [NormedSpace ℂ E] (f : AddCircle T → E) (n : ℤ) : E
--|   The `n`-th Fourier coefficient of a function `AddCircle T → E`, for `E` a complete normed
--|   `ℂ`-vector space, defined as the integral over `AddCircle T` of `fourier (-n) t • f t`.
-- A Bochner integral: junk `0` if `f` is not integrable or `E` is not complete (the docstring
-- assumes "a complete normed `ℂ`-vector space"). The hit
-- `Polynomial.fourierCoeff_toAddCircle_eq_zero_of_lt_zero` is an honest `0`.
declare_well_defined {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    (f : AddCircle T → E) (n : ℤ) :
  fourierCoeff f n if [CompleteSpace E, MeasureTheory.Integrable f AddCircle.haarAddCircle] by
  · exact h_wd_2.bdd_smul 1 (fourier (-n)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by simp)

--| def fourierCoeffOn.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℝ}
--|    (hab : a < b) (f : ℝ → E) (n : ℤ) : E
--|   For a function on `ℝ`, the Fourier coefficients of `f` on `[a, b]` are defined as the Fourier
--|   coefficients of the unique periodic function agreeing with `f` on `Ioc a b`.
-- As `fourierCoeff` (`fourierCoeffOn_eq_integral`): junk `0` if `f` is not integrable on
-- `Ioc a b` or `E` is not complete; `a < b` is a hypothesis.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : ℝ}
    (hab : a < b) (f : ℝ → E) (n : ℤ) :
  fourierCoeffOn hab f n if [CompleteSpace E, MeasureTheory.IntegrableOn f (Set.Ioc a b)] by
  · have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
    have hI : MeasureTheory.IntegrableOn f (Set.Ioc a (a + (b - a))) := by
      simpa using h_wd_2
    have hv : MeasureTheory.Integrable (AddCircle.liftIoc (b - a) a f) MeasureTheory.volume := by
      simp only [AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def]
      have hmp := (MeasureTheory.measurePreserving_subtype_coe
        measurableSet_Ioc).comp
        (AddCircle.measurePreserving_equivIoc (b - a) (a := a))
      exact hmp.integrable_comp_of_integrable (g := f) hI
    have hh : (AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (b - a))) =
        (ENNReal.ofReal (b - a))⁻¹ • MeasureTheory.volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' ENNReal.ofReal_ne_top,
        one_smul]
    rw [hh]
    exact hv.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne')

/-! ## Tags of operations not declared in this module -/
