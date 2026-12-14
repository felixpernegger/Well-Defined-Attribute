module

public import Mathlib.Data.Holor
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `Mathlib.Data.Holor`

The tags that can first be stated in `Mathlib.Data.Holor` (see `scripts/mirror.py`). The imports and
the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Holor.unitVec {α : Type} [Monoid α] [AddMonoid α] (d j : ℕ) : Holor α [d]
--|   The 1-dimensional "unit" holor with 1 in the `j`th position.
-- For `d ≤ j` there is no `j`-th position: the value is the zero holor.
declare_well_defined {α : Type} [Monoid α] [AddMonoid α] (d j : ℕ) :
  Holor.unitVec (α := α) d j if j < d

/-! ## Tags of operations not declared in this module -/
