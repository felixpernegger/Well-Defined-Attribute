import FormalConjecturesForMathlib.NumberTheory.PrimeGap
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Nat.Nth
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.PrimeGap`

Mirror of `FormalConjecturesForMathlib.NumberTheory.PrimeGap` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.PrimeGap`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def primeGap (n : ℕ) : ℕ
--|   The prime gap: the difference between the $n+1$-th and $n$-th prime.
-- `Nat.nth Nat.Prime` is honest (infinitely many primes) and increasing, so the
-- subtraction is not truncated.
-- total

/-! ## Tags of operations not declared in this module -/
