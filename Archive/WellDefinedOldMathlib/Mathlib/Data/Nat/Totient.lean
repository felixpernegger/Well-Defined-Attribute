import Mathlib.Data.Nat.Totient
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Nat.Count
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedOldMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Totient`

Mirror of `Mathlib.Data.Nat.Totient` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Nat.Totient`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.totient (n : ℕ) : ℕ
--|   Euler's totient function. This counts the number of naturals strictly less than `n` which are
--|   coprime with `n`.
-- `totient 0 = 0` agrees with the docstring (no natural is below `0`).
-- total

/-! ## Tags of operations not declared in this module -/
