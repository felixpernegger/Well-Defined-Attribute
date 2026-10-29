module

public import Mathlib.Data.Nat.Fib.Basic
import all Mathlib.Data.Nat.Fib.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Finset.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Fib.Basic`

Mirror of `Mathlib.Data.Nat.Fib.Basic` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Fib.Basic`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.fib (n : ℕ) : ℕ
--|   Implementation of the Fibonacci sequence satisfying `fib 0 = 0, fib 1 = 1, fib (n + 2) = fib n
--|   + fib (n + 1)`.
--|
--|   *Note:* We use a stream iterator for better performance when compared to the naive recursive
--|   implementation.
-- total

--| def Nat.fastFibAux : ℕ → ℕ × ℕ
--|   Computes `(Nat.fib n, Nat.fib (n + 1))` using the binary representation of `n`. Supports
--|   `Nat.fastFib`.
-- skip: implementation detail of `Nat.fastFib`

--| def Nat.fastFib (n : ℕ) : ℕ
--|   Computes `Nat.fib n` using the binary representation of `n`. Proved to be equal to `Nat.fib`
--|   in `Nat.fast_fib_eq`.
-- Equal to `Nat.fib` (`Nat.fast_fib_eq`).
-- total

/-! ## Tags of operations not declared in this module -/
