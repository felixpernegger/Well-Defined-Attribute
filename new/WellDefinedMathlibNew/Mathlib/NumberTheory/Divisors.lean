import Mathlib.NumberTheory.Divisors
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedMathlibNew.Mathlib.Algebra.Ring.CharZero
import WellDefinedMathlibNew.Mathlib.Data.Nat.Log
import WellDefinedMathlibNew.Mathlib.Data.Nat.PrimeFin
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Divisors`

Mirror of `Mathlib.NumberTheory.Divisors` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Divisors`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined trusted (n : ℕ) : n.divisorsAntidiagonal if n ≠ 0

--| def Nat.divisorsAntidiagonalList (n : ℕ) : List (ℕ × ℕ)
--|   Pairs of divisors of a natural number, as a list.
--|
--|   `n.divisorsAntidiagonalList` is the list of pairs `(a, b) : ℕ × ℕ` such that `a * b = n`,
--|   ordered by increasing `a`. By convention, we set `Nat.divisorsAntidiagonalList 0 = []`.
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
