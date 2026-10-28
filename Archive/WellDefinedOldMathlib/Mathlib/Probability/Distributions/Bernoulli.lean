import Mathlib.Probability.Distributions.Bernoulli
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Probability.Density
import WellDefinedOldMathlib.Mathlib.Probability.Moments.Variance

/-!
# Well-definedness tags for `Mathlib.Probability.Distributions.Bernoulli`

Mirror of `Mathlib.Probability.Distributions.Bernoulli` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Probability.Distributions.Bernoulli`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ProbabilityTheory.bernoulliMeasure.{u_1} {X : Type u_1} [MeasurableSpace X] (x y : X)
--|    (p : ↑unitInterval) : MeasureTheory.Measure X
--|   The **Bernoulli distribution** over an arbitrary measurable space `X`. Given `x y : X` and `p
--|   : I` (`I` is the `unitInterval`), it is the measure which gives mass `p` to `{x}` and `1 - p`
--|   to `{y}`.
-- total

/-! ## Tags of operations not declared in this module -/
