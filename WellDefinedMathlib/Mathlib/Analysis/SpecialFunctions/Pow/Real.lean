module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Pow.Real`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Pow.Real` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.rpow (x y : ℝ) : ℝ
--|   The real power function `x ^ y`, defined as the real part of the complex power function. For
--|   `x > 0`, it is equal to `exp (y log x)`. For `x = 0`, one sets `0 ^ 0=1` and `0 ^ y=0` for `y
--|   ≠ 0`. For `x < 0`, the definition is somewhat arbitrary as it depends on the choice of a
--|   complex determination of the logarithm. With our conventions, it is equal to `exp (y log x)
--|   cos (π y)`.
-- Questionable: `0 ^ y = 0` for `y < 0` is documented, and for negative bases
-- the docstring calls the definition "somewhat arbitrary" (as `x ^ y` below).
declare_well_defined (x y : ℝ) : Real.rpow x y if [0 ≤ x, x = 0 → 0 ≤ y] by
  · intro h
    have hx : x = 0 := by exact_mod_cast h
    rcases (h_wd_2 hx).lt_or_eq with h0 | h0
    · right; simpa using h0
    · left; simp [← h0]

/-! ## Tags of operations not declared in this module -/

-- `0 ^ y = 0` for `y < 0`, and for negative bases the docstring calls the definition "somewhat
-- arbitrary".
declare_well_defined (x y : ℝ) : x ^ y if [0 ≤ x, x = 0 → 0 ≤ y]
