module

public import FormalConjecturesForMathlib.NumberTheory.PracticalNumbers
import all FormalConjecturesForMathlib.NumberTheory.PracticalNumbers
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete
public import WellDefinedMathlib.Mathlib.NumberTheory.Divisors

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.PracticalNumbers`

Mirror of `FormalConjecturesForMathlib.NumberTheory.PracticalNumbers` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.PracticalNumbers`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.IsPractical (n : ℕ) : Prop
--|   A natural number $n$ is *practical* if every positive integer $m ≤ n$ can be represented as a
--|   sum of distinct divisors of $n$.
-- total

/-! ## Tags of operations not declared in this module -/
