module

public import FormalConjecturesForMathlib.Data.Nat.Prime.Finset
import all FormalConjecturesForMathlib.Data.Nat.Prime.Finset
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GCDMonoid.Finset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Nat.Prime.Finset`

Mirror of `FormalConjecturesForMathlib.Data.Nat.Prime.Finset` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Nat.Prime.Finset`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.Coprime (S : Finset ℕ) : Prop
--|   A Finset of numbers is coprime, or relatively prime, if its `gcd` is 1.
-- total

/-! ## Tags of operations not declared in this module -/
