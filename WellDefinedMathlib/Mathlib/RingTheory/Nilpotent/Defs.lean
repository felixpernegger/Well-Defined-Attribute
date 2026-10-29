module

public import Mathlib.RingTheory.Nilpotent.Defs
import all Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `Mathlib.RingTheory.Nilpotent.Defs`

Mirror of `Mathlib.RingTheory.Nilpotent.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Nilpotent.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def nilpotencyClass.{u_1} {R : Type u_1} (x : R) [Zero R] [Pow R ℕ] : ℕ
--|   If `x` is nilpotent, the nilpotency class is the smallest natural number `k` such that `x ^ k
--|   = 0`. If `x` is not nilpotent, the nilpotency class takes the junk value `0`.
declare_well_defined {R : Type*} [Zero R] [Pow R ℕ] (x : R) :
    nilpotencyClass x if IsNilpotent x by
  · exact h_wd
  · exact ⟨0, fun k _ => Nat.zero_le k⟩

--| def IsRadical.{u_1} {R : Type u_1} [Dvd R] [Pow R ℕ] (y : R) : Prop
--|   An element `y` in a monoid is radical if for any element `x`, `y` divides `x` whenever it
--|   divides a power of `x`.
-- total

/-! ## Tags of operations not declared in this module -/
