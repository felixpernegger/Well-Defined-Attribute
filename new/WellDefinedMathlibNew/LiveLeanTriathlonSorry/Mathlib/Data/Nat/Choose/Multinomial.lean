import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Data.Finset.Sym
import WellDefinedMathlibNew.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlibNew.Mathlib.Data.Nat.Bits
import WellDefinedMathlibNew.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlibNew.Mathlib.Data.PNat.Basic
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial` (see
`old/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.binom (a b : ℕ) : ℕ
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined (a b : ℕ) : Nat.binom a b if []

--| def Nat.evalBinom : Mathlib.Meta.Positivity.PositivityExt
-- skip: `positivity` extension

/-! ## Tags of operations not declared in this module -/
