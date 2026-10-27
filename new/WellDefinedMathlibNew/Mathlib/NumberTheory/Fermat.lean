import Mathlib.NumberTheory.Fermat
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.NumberTheory.GaussSum
import WellDefinedMathlibNew.Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Fermat`

Mirror of `Mathlib.NumberTheory.Fermat` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Fermat`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.fermatNumber (n : ℕ) : ℕ
--|   Fermat numbers: the `n`-th Fermat number is defined as `2^(2^n) + 1`.
-- total

/-! ## Tags of operations not declared in this module -/
