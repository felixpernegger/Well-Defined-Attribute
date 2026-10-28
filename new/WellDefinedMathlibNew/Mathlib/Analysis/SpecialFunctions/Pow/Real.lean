import Mathlib.Analysis.SpecialFunctions.Pow.Real
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Pow.Real`

Mirror of `Mathlib.Analysis.SpecialFunctions.Pow.Real` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Pow.Real`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.rpow (x y : ℝ) : ℝ
--|   The real power function `x ^ y`, defined as the real part of the complex power function. For
--|   `x > 0`, it is equal to `exp (y log x)`. For `x = 0`, one sets `0 ^ 0=1` and `0 ^ y=0` for `y
--|   ≠ 0`. For `x < 0`, the definition is somewhat arbitrary as it depends on the choice of a
--|   complex determination of the logarithm. With our conventions, it is equal to `exp (y log x)
--|   cos (π y)`.
-- Questionable: `0 ^ y = 0` for `y < 0` is documented, and for negative bases
-- the docstring calls the definition "somewhat arbitrary" (as `x ^ y` below).
declare_well_defined trusted (x y : ℝ) : Real.rpow x y if [0 ≤ x, x = 0 → 0 ≤ y]

--| instance Real.instPow : Pow ℝ ℝ

/-! ## Tags of operations not declared in this module -/

-- `0 ^ y = 0` for `y < 0`, and for negative bases the docstring calls the definition "somewhat
-- arbitrary".
declare_well_defined (x y : ℝ) : x ^ y if [0 ≤ x, x = 0 → 0 ≤ y]
