import Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Data.PNat.Notation`

Mirror of `Mathlib.Data.PNat.Notation` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.PNat.Notation`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def PNat : Type
--|   `ℕ+` is the type of positive natural numbers. It is defined as a subtype, and the VM
--|   representation of `ℕ+` is the same as `ℕ` because the proof is not stored.
-- total

--| def PNat.val : ℕ+ → ℕ
--|   The underlying natural number
-- total

--| instance coePNatNat : Coe ℕ+ ℕ

/-! ## Tags of operations not declared in this module -/
