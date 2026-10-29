module

public import Mathlib.NumberTheory.Divisors
import all Mathlib.NumberTheory.Divisors
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.CharZero
public import WellDefinedMathlib.Mathlib.Data.Nat.Log
public import WellDefinedMathlib.Mathlib.Data.Nat.PrimeFin
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Divisors`

Mirror of `Mathlib.NumberTheory.Divisors` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Divisors`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.divisors (n : ℕ) : Finset ℕ
--|   `divisors n` is the `Finset` of divisors of `n`. By convention, we set `divisors 0 = ∅`.
declare_well_defined (n : ℕ) : Nat.divisors n if n ≠ 0

--| def Nat.properDivisors (n : ℕ) : Finset ℕ
--|   `properDivisors n` is the `Finset` of divisors of `n`, other than `n`. By convention, we set
--|   `properDivisors 0 = ∅`.
-- the docstring should be fixed on properDivisors
declare_well_defined (n : ℕ) : Nat.properDivisors n if n ≠ 0

--| def Nat.divisorsAntidiagonal (n : ℕ) : Finset (ℕ × ℕ)
--|   Pairs of divisors of a natural number as a finset.
--|
--|   `n.divisorsAntidiagonal` is the finset of pairs `(a, b) : ℕ × ℕ` such that `a * b = n`. By
--|   convention, we set `Nat.divisorsAntidiagonal 0 = ∅`.
--|
--|   O(n).
-- As `divisors`: `divisorsAntidiagonal 0 = ∅` is a convention.
-- trusted: delegation, the body maps `n / x` over a filtered set; the guard `x ∣ n` is not used
declare_well_defined trusted (n : ℕ) : n.divisorsAntidiagonal if n ≠ 0

--| def Nat.divisorsAntidiagonalList (n : ℕ) : List (ℕ × ℕ)
--|   Pairs of divisors of a natural number, as a list.
--|
--|   `n.divisorsAntidiagonalList` is the list of pairs `(a, b) : ℕ × ℕ` such that `a * b = n`,
--|   ordered by increasing `a`. By convention, we set `Nat.divisorsAntidiagonalList 0 = []`.
-- trusted: delegation, the body maps `n / x` over a filtered list; the guard `x ∣ n` is not used
declare_well_defined trusted (n : ℕ) : n.divisorsAntidiagonalList if n ≠ 0

--| def Nat.Perfect (n : ℕ) : Prop
--|   `n : ℕ` is perfect if and only the sum of the proper divisors of `n` is `n` and `n` is
--|   positive.
-- total

--| def Int.divisors (z : ℤ) : Finset ℤ
--|   `divisors z` is the `Finset` of divisors of `z`. By convention, we set `divisors 0 = ∅`.
-- As `Nat.divisors`: `divisors 0 = ∅` is a convention.
declare_well_defined (z : ℤ) : z.divisors if z ≠ 0

--| def Int.divisorsAntidiag (z : ℤ) : Finset (ℤ × ℤ)
--|   Pairs of divisors of an integer as a finset.
--|
--|   `z.divisorsAntidiag` is the finset of pairs `(a, b) : ℤ × ℤ` such that `a * b = z`. By
--|   convention, we set `Int.divisorsAntidiag 0 = ∅`.
--|
--|   O(|z|). Computed from `Nat.divisorsAntidiagonal`.
declare_well_defined (z : ℤ) : z.divisorsAntidiag if z ≠ 0

/-! ## Tags of operations not declared in this module -/
