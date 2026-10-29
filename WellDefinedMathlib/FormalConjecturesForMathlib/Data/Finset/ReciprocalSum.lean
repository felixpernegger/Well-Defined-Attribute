module

public import FormalConjecturesForMathlib.Data.Finset.ReciprocalSum
import all FormalConjecturesForMathlib.Data.Finset.ReciprocalSum
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Finset.ReciprocalSum`

Mirror of `FormalConjecturesForMathlib.Data.Finset.ReciprocalSum` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Finset.ReciprocalSum`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.reciprocalSum (A : Finset ℕ) : ℝ
--|   The reciprocal sum of a finite set of natural numbers.
-- `1 / 0 = 0` for the term `a = 0`.
declare_well_defined (A : Finset ℕ) : A.reciprocalSum if 0 ∉ A by
  · intro x hx hx0
    exact h_wd (by simpa [Nat.cast_eq_zero.1 hx0] using hx)

/-! ## Tags of operations not declared in this module -/
