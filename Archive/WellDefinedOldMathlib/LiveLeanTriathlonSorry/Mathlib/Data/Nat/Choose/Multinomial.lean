import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finset.Sym
import WellDefinedOldMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedOldMathlib.Mathlib.Data.Nat.Bits
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.Data.PNat.Basic
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.binom (a b : ℕ) : ℕ
declare_well_defined (a b : ℕ) : Nat.binom a b for body
well_defined_iff (a b : ℕ) : Nat.binom a b if []

--| def Nat.evalBinom : Mathlib.Meta.Positivity.PositivityExt
-- skip: `positivity` extension

/-! ## Tags of operations not declared in this module -/
