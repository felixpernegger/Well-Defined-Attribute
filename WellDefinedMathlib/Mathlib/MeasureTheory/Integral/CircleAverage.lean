module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Well-definedness tags for `Mathlib.MeasureTheory.Integral.CircleAverage`

The tags that can first be stated in `Mathlib.MeasureTheory.Integral.CircleAverage` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.circleAverage.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
--|    (f : ℂ → E) (c : ℂ) (R : ℝ) : E
--|   Define `circleAverage f c R` as the average value of `f` on the circle with center `c` and
--|   radius `R`. This is a real notion, which should not be confused with the complex path integral
--|   notion defined in `circleIntegral` (integrating with respect to `dz`).
-- `CompleteSpace E` is kept: the definition does not require it and the hit names it as the junk
-- case. `CircleIntegrable` is the integrability notion named in the module docstring.
declare_well_defined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (c : ℂ)
    (R : ℝ) :
    Real.circleAverage f c R if [CompleteSpace E, CircleIntegrable f c R] by
  · positivity
  · exact h_wd_2

/-! ## Tags of operations not declared in this module -/
