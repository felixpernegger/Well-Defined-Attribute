import Mathlib.Data.Nat.Choose.Central
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Find
import WellDefinedMathlib.Mathlib.Data.PNat.Notation
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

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
