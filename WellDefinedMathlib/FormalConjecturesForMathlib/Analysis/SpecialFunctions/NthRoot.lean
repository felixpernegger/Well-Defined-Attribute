module

public import FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot
import all FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot`

Mirror of `FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.NthRoot`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.nthRoot (n : ℕ) (r : ℝ) : ℝ
-- `nthRoot 0 r = r ^ (0 : ℝ) = 1` (`0⁻¹ = 0`), and for even `n` a negative `r` goes through
-- the `rpow` junk of negative bases (the module docstring only promises odd `n` on negatives).
declare_well_defined (n : ℕ) (r : ℝ) : Real.nthRoot n r if [n ≠ 0, Even n → 0 ≤ r] by
  · exact Nat.cast_ne_zero.2 h_wd_1
  · exact Nat.cast_ne_zero.2 h_wd_1
  · intro _
    positivity
  · exact Nat.cast_ne_zero.2 h_wd_1
  · exact Nat.cast_ne_zero.2 h_wd_1
  · intro _
    positivity

/-! ## Tags of operations not declared in this module -/
