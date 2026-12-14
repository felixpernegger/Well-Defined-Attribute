module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Complex.Log`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Complex.Log` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Complex.log (x : ℂ) : ℂ
--|   Inverse of the `exp` function. Returns values such that `(log x).im > - π` and `(log x).im ≤
--|   π`. `log 0 = 0`
declare_well_defined (x : ℂ) : Complex.log x if x ≠ 0 by
  all_goals first | exact Complex.normSq_nonneg x | exact norm_pos_iff.2 h_wd

/-! ## Tags of operations not declared in this module -/
