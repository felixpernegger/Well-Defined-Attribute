module

public import Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Find`

The tags that can first be stated in `Mathlib.Data.Nat.Find` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.findGreatest (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
--|   `Nat.findGreatest P n` is the largest `i ≤ n` such that `P i` holds, or `0` if no such `i`
--|   exists
-- Questionable: `0` if no `i ≤ n` satisfies `P` is documented, but `P 0` need not hold.
declare_well_defined (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
  Nat.findGreatest P n if ∃ i ≤ n, P i

/-! ## Tags of operations not declared in this module -/
