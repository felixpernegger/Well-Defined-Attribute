module

public import Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Core

/-!
# Well-definedness tags for `Mathlib.Algebra.Field.Defs`

The tags that can first be stated in `Mathlib.Algebra.Field.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

-- Stated for `GroupWithZero` (`0⁻¹ = 0`, `a / 0 = 0`), so that semifields (`ℚ≥0`), division
-- semirings and groups with zero are covered, not only division rings; a group is total. Their
-- home is `Mathlib.Algebra.GroupWithZero.Defs`, which is not mirrored yet.
-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [GroupWithZero α] (a b : α) : a / b if [b ≠ 0]

-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [GroupWithZero α] (a : α) : a⁻¹ if [a ≠ 0]

-- `0 ^ k = 0⁻¹ ^ (-k) = 0` for negative `k`.
-- trusted: no value (an operation of a class)
declare_well_defined trusted {α : Type*} [GroupWithZero α] (a : α) (k : ℤ) :
  a ^ k if a = 0 → 0 ≤ k
