import Mathlib.Data.Nat.Choose.Central
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Choose.Basic
import WellDefinedOldMathlib.Mathlib.Data.Nat.Find
import WellDefinedOldMathlib.Mathlib.Data.PNat.Basic
import WellDefinedOldMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Choose.Central`

Mirror of `Mathlib.Data.Nat.Choose.Central` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Choose.Central`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.centralBinom (n : ℕ) : ℕ
--|   The central binomial coefficient, `Nat.choose (2 * n) n`.
-- total

/-! ## Tags of operations not declared in this module -/
