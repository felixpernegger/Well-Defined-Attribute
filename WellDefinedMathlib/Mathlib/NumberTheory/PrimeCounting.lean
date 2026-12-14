module

public import Mathlib.NumberTheory.PrimeCounting
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.PrimeCounting`

The tags that can first be stated in `Mathlib.NumberTheory.PrimeCounting` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

-- `Nat.nth` is declared in `Mathlib.Data.Nat.Nth`, but the condition needs `Set.encard`.
declare_well_defined (p : ℕ → Prop) (n : ℕ) : Nat.nth p n if
  n < Set.encard (Set.ofPred p)
