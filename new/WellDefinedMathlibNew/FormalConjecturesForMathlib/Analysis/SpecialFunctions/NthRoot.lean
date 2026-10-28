import FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot`

Mirror of `FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot` (see
`new/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Real.nthRoot (n : ℕ) (r : ℝ) : ℝ
-- `nthRoot 0 r = r ^ (0 : ℝ) = 1` (`0⁻¹ = 0`), and for even `n` a negative `r` goes through
-- the `rpow` junk of negative bases (the module docstring only promises odd `n` on negatives).
declare_well_defined trusted (n : ℕ) (r : ℝ) : Real.nthRoot n r if [n ≠ 0, Even n → 0 ≤ r]

/-! ## Tags of operations not declared in this module -/
