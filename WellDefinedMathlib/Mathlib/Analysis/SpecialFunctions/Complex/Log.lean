module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import all Mathlib.Analysis.SpecialFunctions.Complex.Log
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Complex.Log`

Mirror of `Mathlib.Analysis.SpecialFunctions.Complex.Log` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Complex.Log`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.log (x : ℂ) : ℂ
--|   Inverse of the `exp` function. Returns values such that `(log x).im > - π` and `(log x).im ≤
--|   π`. `log 0 = 0`
declare_well_defined (x : ℂ) : Complex.log x if x ≠ 0 by
  all_goals first | exact Complex.normSq_nonneg x | exact norm_pos_iff.2 h_wd

--| def Complex.expOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ
--|   `Complex.exp` as an `OpenPartialHomeomorph` with `source = {z | -π < im z < π}` and `target =
--|   {z | 0 < re z} ∪ {z | im z ≠ 0}` (a.k.a. `slitPlane`). This definition is used to prove that
--|   `Complex.log` is complex differentiable at all points but the negative real semi-axis.
-- total

/-! ## Tags of operations not declared in this module -/
