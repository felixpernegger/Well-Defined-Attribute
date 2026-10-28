import Mathlib.Analysis.SpecialFunctions.Complex.Log
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Complex.Arg
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Complex.Log`

Mirror of `Mathlib.Analysis.SpecialFunctions.Complex.Log` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Complex.Log`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Complex.log (x : ℂ) : ℂ
--|   Inverse of the `exp` function. Returns values such that `(log x).im > - π` and `(log x).im ≤
--|   π`. `log 0 = 0`
declare_well_defined trusted (x : ℂ) : Complex.log x if x ≠ 0

--| def Complex.expOpenPartialHomeomorph : OpenPartialHomeomorph ℂ ℂ
--|   `Complex.exp` as an `OpenPartialHomeomorph` with `source = {z | -π < im z < π}` and `target =
--|   {z | 0 < re z} ∪ {z | im z ≠ 0}` (a.k.a. `slitPlane`). This definition is used to prove that
--|   `Complex.log` is complex differentiable at all points but the negative real semi-axis.
-- total

/-! ## Tags of operations not declared in this module -/
