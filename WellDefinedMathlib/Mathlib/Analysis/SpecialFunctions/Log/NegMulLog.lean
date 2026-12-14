module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog`

The tags that can first be stated in `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.negMulLog (x : ℝ) : ℝ
--|   The function `x ↦ - x * log x` from `ℝ` to `ℝ`.
-- Questionable: undocumented: for `x < 0` it inherits the `Real.log` junk
-- (`-x * log |x|`); `negMulLog 0 = 0` is the continuous extension (entropy convention).
-- trusted: false obligation, the body uses `Real.log x` which needs `0 < x`, but `x = 0` is the
-- honest continuous extension
declare_well_defined trusted (x : ℝ) : Real.negMulLog x if 0 ≤ x

/-! ## Tags of operations not declared in this module -/
