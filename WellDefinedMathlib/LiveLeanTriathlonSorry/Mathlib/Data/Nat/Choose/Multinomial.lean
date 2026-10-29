module

public import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial
import all LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Finset.Sym
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.binom (a b : ℕ) : ℕ
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined (a b : ℕ) : Nat.binom a b if []

--| def Nat.evalBinom : Mathlib.Meta.Positivity.PositivityExt
-- skip: `positivity` extension

/-! ## Tags of operations not declared in this module -/
