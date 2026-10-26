import Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Choose.Basic
import WellDefinedMathlibNew.Mathlib.Data.Nat.Find
import WellDefinedMathlibNew.Mathlib.Data.PNat.Basic
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Choose.Central`

Mirror of `Mathlib.Data.Nat.Choose.Central` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Choose.Central`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.centralBinom (n : ℕ) : ℕ
--|   The central binomial coefficient, `Nat.choose (2 * n) n`.
-- total

/-! ## Tags of operations not declared in this module -/
