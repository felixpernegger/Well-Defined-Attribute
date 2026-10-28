import Mathlib.Algebra.Order.Round
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Floor.Defs
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.List.Defs
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Factorial.Basic
import WellDefinedOldMathlib.Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Round`

Mirror of `Mathlib.Algebra.Order.Round` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Order.Round`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def round.{u_2} {α : Type u_2} [Ring α] [LinearOrder α] [FloorRing α] (x : α) : ℤ
--|   `round x` rounds `x` to the nearest integer, breaking ties towards positive infinity.
--|
--|   `round (0.5 : ℚ) = 1`.
-- Ties towards `+∞` are documented and an honest nearest integer.
-- total

/-! ## Tags of operations not declared in this module -/
