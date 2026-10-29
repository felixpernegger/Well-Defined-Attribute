module

public import Mathlib.Algebra.GCDMonoid.Finset
import all Mathlib.Algebra.GCDMonoid.Finset
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Image

/-!
# Well-definedness tags for `Mathlib.Algebra.GCDMonoid.Finset`

Mirror of `Mathlib.Algebra.GCDMonoid.Finset` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.GCDMonoid.Finset`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.lcm.{u_2, u_3} {α : Type u_2} {β : Type u_3} [CommMonoidWithZero α]
--|    [NormalizedGCDMonoid α] (s : Finset β) (f : β → α) : α
--|   Least common multiple of a finite set
-- `lcm ∅ f = 1`: `1` is the neutral element of `lcm`.
-- total

--| def Finset.gcd.{u_2, u_3} {α : Type u_2} {β : Type u_3} [CommMonoidWithZero α]
--|    [NormalizedGCDMonoid α] (s : Finset β) (f : β → α) : α
--|   Greatest common divisor of a finite set
-- `gcd ∅ f = 0`: `0` is the neutral element of `gcd`.
-- total

/-! ## Tags of operations not declared in this module -/
