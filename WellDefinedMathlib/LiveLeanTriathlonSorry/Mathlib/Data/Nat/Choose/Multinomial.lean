module

public import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`

The tags that can first be stated in `LiveLeanTriathlonSorry.Mathlib.Data.Nat.Choose.Multinomial`
(see `scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.binom (a b : ℕ) : ℕ
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined (a b : ℕ) : Nat.binom a b if []

/-! ## Tags of operations not declared in this module -/
