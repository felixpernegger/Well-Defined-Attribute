module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import all Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Complex.Arg`

Mirror of `Mathlib.Analysis.SpecialFunctions.Complex.Arg` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Complex.Arg`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.arg (x : ℂ) : ℝ
--|   `arg` returns values in the range $(-π, π]$, such that for `x ≠ 0`, `sin (arg x) = x.im /
--|   x.abs` and `cos (arg x) = x.re / x.abs`, `arg 0` defaults to `0`
declare_well_defined (x : ℂ) : Complex.arg x if x ≠ 0 by
  all_goals
    have hn : 0 < ‖x‖ := norm_pos_iff.2 h_wd
    first
    | exact Complex.normSq_nonneg x
    | exact hn.ne'
    | simpa using (abs_le.1 (Complex.abs_im_div_norm_le_one x)).1
    | simpa using (abs_le.1 (Complex.abs_im_div_norm_le_one x)).2
    | simpa using (abs_le.1 (Complex.abs_im_div_norm_le_one (-x))).1
    | simpa using (abs_le.1 (Complex.abs_im_div_norm_le_one (-x))).2

/-! ## Tags of operations not declared in this module -/
