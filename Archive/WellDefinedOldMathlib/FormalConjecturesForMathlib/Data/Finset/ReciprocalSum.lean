import FormalConjecturesForMathlib.Data.Finset.ReciprocalSum
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedOldMathlib.Mathlib.Data.Finset.Prod
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.Nat.Find
import WellDefinedOldMathlib.Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Finset.ReciprocalSum`

Mirror of `FormalConjecturesForMathlib.Data.Finset.ReciprocalSum` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Finset.ReciprocalSum`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.reciprocalSum (A : Finset ℕ) : ℝ
--|   The reciprocal sum of a finite set of natural numbers.
-- `1 / 0 = 0` for the term `a = 0`.
declare_well_defined (A : Finset ℕ) : A.reciprocalSum if 0 ∉ A

/-! ## Tags of operations not declared in this module -/
