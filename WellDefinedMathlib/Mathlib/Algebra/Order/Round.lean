module

public import Mathlib.Algebra.Order.Round
import all Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.List.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorial.Basic
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Round`

Mirror of `Mathlib.Algebra.Order.Round` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Algebra.Order.Round`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def round.{u_2} {α : Type u_2} [Ring α] [LinearOrder α] [FloorRing α] (x : α) : ℤ
--|   `round x` rounds `x` to the nearest integer, breaking ties towards positive infinity.
--|
--|   `round (0.5 : ℚ) = 1`.
-- Ties towards `+∞` are documented and an honest nearest integer.
-- total

/-! ## Tags of operations not declared in this module -/
