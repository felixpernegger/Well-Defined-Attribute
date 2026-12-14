module

public import Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.RingTheory.Nilpotent.Defs`

The tags that can first be stated in `Mathlib.RingTheory.Nilpotent.Defs` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def nilpotencyClass.{u_1} {R : Type u_1} (x : R) [Zero R] [Pow R ℕ] : ℕ
--|   If `x` is nilpotent, the nilpotency class is the smallest natural number `k` such that `x ^ k
--|   = 0`. If `x` is not nilpotent, the nilpotency class takes the junk value `0`.
declare_well_defined {R : Type*} [Zero R] [Pow R ℕ] (x : R) :
    nilpotencyClass x if IsNilpotent x by
  · exact h_wd

/-! ## Tags of operations not declared in this module -/
