module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import all Mathlib.Analysis.SpecialFunctions.Log.Base
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Data.Int.Log

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Log.Base`

Mirror of `Mathlib.Analysis.SpecialFunctions.Log.Base` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Log.Base`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.logb (b x : ℝ) : ℝ
--|   The real logarithm in a given base. As with the natural logarithm, we define `logb b x` to be
--|   `logb b |x|` for `x < 0`, and `0` for `x = 0`.
-- `logb b x = log x / log b`. As for `Real.log`, `x ≤ 0` is junk (`log |x|`, `0`); the bases
-- `0`, `1` and `-1` give `0` (undocumented), negative bases act as `|b|`.
declare_well_defined (b x : ℝ) : Real.logb b x if [0 < b, b ≠ 1, 0 < x] by
  · exact Real.log_ne_zero_of_pos_of_ne_one h_wd_1 h_wd_2

/-! ## Tags of operations not declared in this module -/
