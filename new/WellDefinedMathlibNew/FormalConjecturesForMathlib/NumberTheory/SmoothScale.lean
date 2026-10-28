import FormalConjecturesForMathlib.NumberTheory.SmoothScale
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.Deriv.Basic
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Operator.Mul
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Log.Basic
import WellDefinedMathlibNew.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.SmoothScale`

Mirror of `FormalConjecturesForMathlib.NumberTheory.SmoothScale` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.SmoothScale`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def scaleL (n : ℕ) : ℝ
--|   The scale $L(n)=\exp(\sqrt{\log n\log\log n})$.
-- `log 0`, `log (log 1)` are junk and `log 2 * log (log 2) < 0` is clamped by `sqrt`;
-- from `n = 3` on (`log n > 1`) the formula is honest.
declare_well_defined trusted (n : ℕ) : scaleL n if 3 ≤ n

/-! ## Tags of operations not declared in this module -/
