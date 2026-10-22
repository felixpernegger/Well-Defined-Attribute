import Mathlib.NumberTheory.PrimeCounting
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlib.Mathlib.Data.Nat.Nth
import WellDefinedMathlib.Mathlib.Data.ZMod.Basic
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Well-definedness tags for `Mathlib.NumberTheory.PrimeCounting`

Mirror of `Mathlib.NumberTheory.PrimeCounting` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.PrimeCounting`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.primeCounting' : ℕ → ℕ
--|   A variant of the traditional prime counting function which gives the number of primes
--|   *strictly* less than the input. More convenient for avoiding off-by-one errors.
--|
--|   With `open scoped Nat.Prime`, this has notation `π'`.

--| def Nat.primeCounting (n : ℕ) : ℕ
--|   The prime counting function: Returns the number of primes less than or equal to the input.
--|
--|   With `open scoped Nat.Prime`, this has notation `π`.

--| def Nat.primesBelow (n : ℕ) : Finset ℕ
--|   `primesBelow n` is the set of primes less than `n` as a `Finset`.

--| def Nat.primesLE (n : ℕ) : Finset ℕ
--|   `primesLE n` is the set of primes less than or equal to `n` as a `Finset`.

/-! ## Tags of operations not declared in this module -/

-- `Nat.nth` is declared in `Mathlib.Data.Nat.Nth`, but the condition needs `Set.encard`.
declare_well_defined (p : ℕ → Prop) (n : ℕ) : Nat.nth p n if
  n < Set.encard (Set.ofPred p)
