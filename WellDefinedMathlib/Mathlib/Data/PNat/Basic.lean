module

public import Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.Set.Operations

/-!
# Well-definedness tags for `Mathlib.Data.PNat.Basic`

The tags that can first be stated in `Mathlib.Data.PNat.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

-- Questionable: `a - b = 1` for `a ≤ b` is documented, but there is no positive difference.
declare_well_defined (a b : ℕ+) : a - b if b < a by
  · exact_mod_cast h_wd.le
