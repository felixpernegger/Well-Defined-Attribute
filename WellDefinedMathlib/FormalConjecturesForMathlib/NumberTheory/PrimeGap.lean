module

public import FormalConjecturesForMathlib.NumberTheory.PrimeGap
import all FormalConjecturesForMathlib.NumberTheory.PrimeGap
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Nth
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.PrimeGap`

Mirror of `FormalConjecturesForMathlib.NumberTheory.PrimeGap` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.PrimeGap`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def primeGap (n : ℕ) : ℕ
--|   The prime gap: the difference between the $n+1$-th and $n$-th prime.
-- `Nat.nth Nat.Prime` is honest (infinitely many primes) and increasing, so the
-- subtraction is not truncated.
-- total

/-! ## Tags of operations not declared in this module -/
