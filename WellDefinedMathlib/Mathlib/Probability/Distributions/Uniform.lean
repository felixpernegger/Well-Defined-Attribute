module

public import Mathlib.Probability.Distributions.Uniform
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Probability.Density
public import WellDefinedMathlib.Mathlib.Probability.Moments.Variance

/-!
# Well-definedness tags for `Mathlib.Probability.Distributions.Uniform`

The tags that can first be stated in `Mathlib.Probability.Distributions.Uniform` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def MeasureTheory.pdf.uniformPDF.{u_1} {E : Type u_1} [MeasurableSpace E] (s : Set E)
--|    (x : E) (μ : MeasureTheory.Measure E := by volume_tac) : ENNReal
--|   The density of the uniform measure on a set with respect to itself. This allows us to abstract
--|   away the choice of random variable and probability space.
-- Questionable: undocumented: for `μ s = 0` or `μ s = ∞` there is no uniform
-- distribution on `s` (`μ[|s] = 0`); the value (`∞` resp. `0` on `s`) is only an a.e. density of
-- the junk measure `0`.
declare_well_defined {E : Type*} [MeasurableSpace E] (s : Set E) (x : E)
    (μ : MeasureTheory.Measure E) :
  MeasureTheory.pdf.uniformPDF s x μ if [μ s ≠ 0, μ s ≠ ⊤]

/-! ## Tags of operations not declared in this module -/
