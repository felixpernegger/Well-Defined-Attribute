module

public import Mathlib.Data.Nat.PadicValNat
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity

/-!
# Well-definedness tags for `Mathlib.Data.Nat.PadicValNat`

The tags that can first be stated in `Mathlib.Data.Nat.PadicValNat` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def padicValNat (p n : ℕ) : ℕ
--|   For `p ≠ 1`, the `p`-adic valuation of a natural `n ≠ 0` is the largest natural number `k`
--|   such that `p^k` divides `n`. If `n = 0` or `p = 1`, then `padicValNat p n` defaults to `0`.
-- Questionable: the docstring documents `0` for `n = 0` or `p = 1`, where no largest
-- such power exists (`0` has no factorization).
declare_well_defined (p n : ℕ) : padicValNat p n if [p ≠ 1, n ≠ 0]

/-! ## Tags of operations not declared in this module -/
