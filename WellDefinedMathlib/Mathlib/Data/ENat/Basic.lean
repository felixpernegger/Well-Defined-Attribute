module

public import Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.ENat.Basic`

The tags that can first be stated in `Mathlib.Data.ENat.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ENat.toNat : ℕ∞ → ℕ
--|   Conversion of `ℕ∞` to `ℕ` sending `∞` to `0`.
-- Questionable: `toNat ⊤ = 0` is documented, but `⊤` is not a natural number.
declare_well_defined (x : ℕ∞) : x.toNat if x ≠ ⊤

/-! ## Tags of operations not declared in this module -/

-- Truncated subtraction, also `⊤ - ⊤ = 0`.
declare_well_defined (a b : ℕ∞) : a - b if [b ≤ a, b ≠ ⊤]
