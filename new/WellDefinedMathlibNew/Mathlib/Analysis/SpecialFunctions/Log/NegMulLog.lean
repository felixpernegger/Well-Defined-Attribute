import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.LogDeriv
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Algebra.Exponential
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog`

Mirror of `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Log.NegMulLog`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.negMulLog (x : ℝ) : ℝ
--|   The function `x ↦ - x * log x` from `ℝ` to `ℝ`.
-- Questionable: undocumented: for `x < 0` it inherits the `Real.log` junk
-- (`-x * log |x|`); `negMulLog 0 = 0` is the continuous extension (entropy convention).
declare_well_defined trusted (x : ℝ) : Real.negMulLog x if 0 ≤ x

/-! ## Tags of operations not declared in this module -/
