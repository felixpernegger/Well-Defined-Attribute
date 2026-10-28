import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Complex.Arg`

Mirror of `Mathlib.Analysis.SpecialFunctions.Complex.Arg` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Complex.Arg`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Complex.arg (x : ℂ) : ℝ
--|   `arg` returns values in the range $(-π, π]$, such that for `x ≠ 0`, `sin (arg x) = x.im /
--|   x.abs` and `cos (arg x) = x.re / x.abs`, `arg 0` defaults to `0`
declare_well_defined trusted (x : ℂ) : Complex.arg x if x ≠ 0

/-! ## Tags of operations not declared in this module -/
