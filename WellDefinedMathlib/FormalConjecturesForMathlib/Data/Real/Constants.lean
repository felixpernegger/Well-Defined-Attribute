module

public import FormalConjecturesForMathlib.Data.Real.Constants
import all FormalConjecturesForMathlib.Data.Real.Constants
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Real.Constants`

Mirror of `FormalConjecturesForMathlib.Data.Real.Constants` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Real.Constants`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def gompertzConstant : ℝ
--|   **Gompertz constant** $$\delta = -e * \int_1^∞ e^{-t}/t dt \approx 0.59634$$
-- The integrand is integrable on `(1, ∞)`. MISFORMALIZED: the value is `-e·E₁(1) ≈ -0.596`,
-- but the Gompertz constant is `e·E₁(1) = -e·Ei(-1) ≈ 0.596` (as the docstring's approximation
-- says): the sign is wrong, `∫_1^∞ e^{-t}/t = E₁(1) = -Ei(-1)`. Transcendence statements are not
-- affected (`x` is transcendental iff `-x` is).
-- total

--| def catalanConstant : ℝ
--|   **Catalan's constant** $$G = \sum_{n=0}^∞ (-1)^n / (2n + 1)^2 \approx 0.91596$$
-- Absolutely summable.
-- total

/-! ## Tags of operations not declared in this module -/
