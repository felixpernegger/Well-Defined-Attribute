module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import all Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`

Mirror of `Mathlib.Analysis.SpecialFunctions.Gamma.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.GammaIntegral (s : ℂ) : ℂ
--|   Euler's integral for the `Γ` function (of a complex variable `s`), defined as `∫ x in Ioi 0,
--|   exp (-x) * x ^ (s - 1)`.
--|
--|   See `Complex.GammaIntegral_convergent` for a proof of the convergence of the integral for `0 <
--|   re s`.
-- Euler's integral converges only for `0 < s.re` (`GammaIntegral_convergent`).
declare_well_defined (s : ℂ) : Complex.GammaIntegral s if 0 < s.re by
  · infer_instance
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx h0
    exact absurd (by exact_mod_cast h0) (ne_of_gt hx)
  · exact Complex.GammaIntegral_convergent h_wd

--| def Complex.partialGamma (s : ℂ) (X : ℝ) : ℂ
--|   The indefinite version of the `Γ` function, `Γ(s, X) = ∫ x ∈ 0..X, exp(-x) x ^ (s - 1)`.
-- The integrand is not integrable at `0` for `s.re ≤ 0` (Bochner junk).
-- trusted: hard, the integrand is interval integrable on `0..X`, but Mathlib proves it only for
-- `0 ≤ X` (privately)
declare_well_defined trusted (s : ℂ) (X : ℝ) : Complex.partialGamma s X if 0 < s.re

--| def Complex.Gamma (s : ℂ) : ℂ
--|   The `Γ` function (of a complex variable `s`).
-- `Γ` has poles at `0, -1, -2, …`, where the value is `0` (`Gamma_neg_nat_eq_zero`).
-- trusted: false obligation, `⌊1 - s.re⌋₊` needs `0 ≤ 1 - s.re`; the clamp to `0` for `1 < s.re`
-- is intended (any `n` with `0 < s.re + n` works)
declare_well_defined trusted (s : ℂ) : Complex.Gamma s if ∀ n : ℕ, s ≠ -(n : ℂ)

--| def Real.Gamma (s : ℝ) : ℝ
--|   The `Γ` function (of a real variable `s`).
-- `Γ` has poles at `0, -1, -2, …`, where the value is `0` (`Gamma_neg_nat_eq_zero`).
declare_well_defined (s : ℝ) : Real.Gamma s if ∀ n : ℕ, s ≠ -(n : ℝ) by
  · intro n
    exact_mod_cast h_wd n

/-! ## Tags of operations not declared in this module -/
