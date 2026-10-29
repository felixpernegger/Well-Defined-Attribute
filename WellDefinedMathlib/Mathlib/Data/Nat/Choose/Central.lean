module

public import Mathlib.Data.Nat.Choose.Central
import all Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Choose.Central`

Mirror of `Mathlib.Data.Nat.Choose.Central` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Choose.Central`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.centralBinom (n : ℕ) : ℕ
--|   The central binomial coefficient, `Nat.choose (2 * n) n`.
-- total

/-! ## Tags of operations not declared in this module -/
