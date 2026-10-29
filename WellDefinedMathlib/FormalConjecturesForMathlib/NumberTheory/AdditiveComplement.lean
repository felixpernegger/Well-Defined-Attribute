module

public import FormalConjecturesForMathlib.NumberTheory.AdditiveComplement
import all FormalConjecturesForMathlib.NumberTheory.AdditiveComplement
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.AdditiveComplement`

Mirror of `FormalConjecturesForMathlib.NumberTheory.AdditiveComplement` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.AdditiveComplement`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsAdditiveComplement (A B : Set ℕ) : Prop
--|   `A` and `B` are *additive complements* if `A + B` contains all large integers.
-- total

/-! ## Tags of operations not declared in this module -/
