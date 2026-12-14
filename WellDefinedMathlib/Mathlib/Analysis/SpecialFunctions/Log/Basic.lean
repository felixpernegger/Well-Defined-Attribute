module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Complex.Trigonometric
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Log.Basic`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Log.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.log (x : ℝ) : ℝ
--|   The real logarithm function, equal to the inverse of the exponential for `x > 0`, to `log |x|`
--|   for `x < 0`, and to `0` for `0`. We use this unconventional extension to `(-∞, 0]` as it gives
--|   the formula `log (x * y) = log x + log y` for all nonzero `x` and `y`, and the derivative of
--|   `log` is `1/x` away from `0`.
declare_well_defined (x : ℝ) : Real.log x if 0 < x

/-! ## Tags of operations not declared in this module -/
