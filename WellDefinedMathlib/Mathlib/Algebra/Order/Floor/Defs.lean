module

public import Mathlib.Algebra.Order.Floor.Defs
import all Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.Lex
public import WellDefinedMathlib.Mathlib.Order.SymmDiff
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.Algebra.Order.Floor.Defs`

Mirror of `Mathlib.Algebra.Order.Floor.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Order.Floor.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance instFloorSemiringNat : FloorSemiring ℕ

--| def Nat.floor.{u_1} {α : Type u_1} [Semiring α] [PartialOrder α] [FloorSemiring α] : α → ℕ
--|   `⌊a⌋₊` is the greatest natural `n` such that `n ≤ a`. If `a` is negative, then `⌊a⌋₊ = 0`.
-- Questionable: `⌊a⌋₊ = 0` for negative `a` is documented, but no natural number is below `a`.
declare_well_defined {α : Type*} [Semiring α] [PartialOrder α] [FloorSemiring α] (a : α) :
  Nat.floor a if 0 ≤ a

--| def Nat.ceil.{u_1} {α : Type u_1} [Semiring α] [PartialOrder α] [FloorSemiring α] : α → ℕ
--|   `⌈a⌉₊` is the least natural `n` such that `a ≤ n`
-- total

--| instance instFloorRingInt : FloorRing ℤ

--| def FloorRing.ofFloor.{u_3} (α : Type u_3) [Ring α] [LinearOrder α] [IsOrderedRing α]
--|    (floor : α → ℤ) (gc_coe_floor : GaloisConnection Int.cast floor) : FloorRing α
--|   A `FloorRing` constructor from the `floor` function alone.
-- total

--| def FloorRing.ofCeil.{u_3} (α : Type u_3) [Ring α] [LinearOrder α] [IsOrderedRing α]
--|    (ceil : α → ℤ) (gc_ceil_coe : GaloisConnection ceil Int.cast) : FloorRing α
--|   A `FloorRing` constructor from the `ceil` function alone.
-- total

--| def FloorRing.ofBounded.{u_3} (α : Type u_3) [Ring α] [LinearOrder α] [IsOrderedRing α]
--|    [Nontrivial α] (bounded : ∀ (x : α), ∃ n, x ≤ ↑n) : FloorRing α
--|   Construct a `FloorRing` instance noncomputably, from the hypothesis that every element is
--|   bounded above by a natural number.
-- total

--| def Int.floor.{u_1} {α : Type u_1} [Ring α] [LinearOrder α] [FloorRing α] : α → ℤ
--|   `Int.floor a` is the greatest integer `z` such that `z ≤ a`. It is denoted with `⌊a⌋`.
-- total

--| def Int.ceil.{u_1} {α : Type u_1} [Ring α] [LinearOrder α] [FloorRing α] : α → ℤ
--|   `Int.ceil a` is the smallest integer `z` such that `a ≤ z`. It is denoted with `⌈a⌉`.
-- total

--| def Int.fract.{u_1} {α : Type u_1} [Ring α] [LinearOrder α] [FloorRing α] (a : α) : α
--|   `Int.fract a` the fractional part of `a`, is `a` minus its floor.
-- total

--| instance FloorRing.toFloorSemiring.{u_1} {α : Type u_1} [Ring α] [LinearOrder α]
--|    [FloorRing α] : FloorSemiring α

/-! ## Tags of operations not declared in this module -/
