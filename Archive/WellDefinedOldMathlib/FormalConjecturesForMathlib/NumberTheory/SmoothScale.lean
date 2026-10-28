import FormalConjecturesForMathlib.NumberTheory.SmoothScale
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedOldMathlib.Mathlib.Analysis.Normed.Operator.Mul
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic
import WellDefinedOldMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.SmoothScale`

Mirror of `FormalConjecturesForMathlib.NumberTheory.SmoothScale` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.SmoothScale`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def scaleL (n : ℕ) : ℝ
--|   The scale $L(n)=\exp(\sqrt{\log n\log\log n})$.
-- `log 0`, `log (log 1)` are junk and `log 2 * log (log 2) < 0` is clamped by `sqrt`;
-- from `n = 3` on (`log n > 1`) the formula is honest.
declare_well_defined (n : ℕ) : scaleL n if 3 ≤ n

/-! ## Tags of operations not declared in this module -/
