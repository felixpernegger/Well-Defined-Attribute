import FormalConjecturesForMathlib.Data.Finset.ReciprocalSum
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Find
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Finset.ReciprocalSum`

Mirror of `FormalConjecturesForMathlib.Data.Finset.ReciprocalSum` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Finset.ReciprocalSum`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.reciprocalSum (A : Finset ℕ) : ℝ
--|   The reciprocal sum of a finite set of natural numbers.
-- `1 / 0 = 0` for the term `a = 0`.
declare_well_defined trusted (A : Finset ℕ) : A.reciprocalSum if 0 ∉ A

/-! ## Tags of operations not declared in this module -/
