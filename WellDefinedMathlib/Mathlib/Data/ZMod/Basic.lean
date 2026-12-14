module

public import Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement

/-!
# Well-definedness tags for `Mathlib.Data.ZMod.Basic`

The tags that can first be stated in `Mathlib.Data.ZMod.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ZMod.val {n : ℕ} : ZMod n → ℕ
--|   `val a` is a natural number defined as:
--|   - for `a : ZMod 0` it is the absolute value of `a`
--|   - for `a : ZMod n` with `0 < n` it is the least natural number in the equivalence class
--|
--|   See `ZMod.valMinAbs` for a variant that takes values in the integers.
-- Questionable: `val` on `ZMod 0 = ℤ` is documented as `Int.natAbs`, which is
-- not a representative of the class of a negative integer.
declare_well_defined {n : ℕ} (a : ZMod n) : a.val if n ≠ 0

--| def ZMod.inv (n : ℕ) : ZMod n → ZMod n
--|   The inversion on `ZMod n`. It is setup in such a way that `a * a⁻¹` is equal to `gcd a.val n`.
--|   In particular, if `a` is coprime to `n`, and hence a unit, `a * a⁻¹ = 1`.
-- As `a⁻¹` below: `a * a⁻¹ = gcd a.val n`, so the value is junk unless `a` is a unit.
declare_well_defined (n : ℕ) (a : ZMod n) : ZMod.inv n a if IsUnit a

/-! ## Tags of operations not declared in this module -/

-- `ZMod.inv`: `a * a⁻¹ = gcd a.val n`, so `a⁻¹` is a junk value unless `a` is a unit.
declare_well_defined (n : ℕ) (a : ZMod n) : a⁻¹ if [IsUnit a]
