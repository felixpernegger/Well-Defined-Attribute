module

public import Mathlib.Probability.Distributions.Gaussian.Real
import all Mathlib.Probability.Distributions.Gaussian.Real
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import WellDefinedMathlib.Mathlib.Probability.Moments.ComplexMGF

/-!
# Well-definedness tags for `Mathlib.Probability.Distributions.Gaussian.Real`

Mirror of `Mathlib.Probability.Distributions.Gaussian.Real` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Distributions.Gaussian.Real`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ProbabilityTheory.gaussianPDFReal (μ : ℝ) (v : NNReal) (x : ℝ) : ℝ
--|   Probability density function of the Gaussian distribution with mean `μ` and variance `v`.
-- `0` for `v = 0` (`gaussianPDFReal_zero_var`): the degenerate Gaussian `dirac μ` has no
-- density. Not documented.
declare_well_defined (μ : ℝ) (v : NNReal) (x : ℝ) :
  ProbabilityTheory.gaussianPDFReal μ v x if v ≠ 0 by
  · positivity
  · have : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 h_wd
    positivity
  · have : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 h_wd
    positivity

--| def ProbabilityTheory.gaussianPDF (μ : ℝ) (v : NNReal) (x : ℝ) : ENNReal
--|   The pdf of a Gaussian distribution on ℝ with mean `μ` and variance `v`.
-- As `gaussianPDFReal` (`gaussianPDF_zero_var`).
declare_well_defined (μ : ℝ) (v : NNReal) (x : ℝ) :
  ProbabilityTheory.gaussianPDF μ v x if v ≠ 0 by
  · exact ProbabilityTheory.gaussianPDFReal_nonneg μ v x

--| def ProbabilityTheory.gaussianReal (μ : ℝ) (v : NNReal) : MeasureTheory.Measure ℝ
--|   A Gaussian distribution on `ℝ` with mean `μ` and variance `v`.
-- `dirac μ` for `v = 0` is the honest degenerate Gaussian.
-- total

/-! ## Tags of operations not declared in this module -/
