import Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.Units.Basic
import WellDefinedMathlibNew.Mathlib.Data.Finset.Max
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `Mathlib.RingTheory.Nilpotent.Defs`

Mirror of `Mathlib.RingTheory.Nilpotent.Defs` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Nilpotent.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def nilpotencyClass.{u_1} {R : Type u_1} (x : R) [Zero R] [Pow R ℕ] : ℕ
--|   If `x` is nilpotent, the nilpotency class is the smallest natural number `k` such that `x ^ k
--|   = 0`. If `x` is not nilpotent, the nilpotency class takes the junk value `0`.
declare_well_defined trusted {R : Type*} [Zero R] [Pow R ℕ] (x : R) :
    nilpotencyClass x if IsNilpotent x

--| def IsRadical.{u_1} {R : Type u_1} [Dvd R] [Pow R ℕ] (y : R) : Prop
--|   An element `y` in a monoid is radical if for any element `x`, `y` divides `x` whenever it
--|   divides a power of `x`.
-- total

/-! ## Tags of operations not declared in this module -/
