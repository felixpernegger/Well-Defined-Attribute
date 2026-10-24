import Mathlib.Data.Nat.Factorization.Defs
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
import WellDefinedMathlib.Mathlib.Data.ENat.Basic
import WellDefinedMathlib.Mathlib.Data.Finset.Max
import WellDefinedMathlib.Mathlib.Data.Finset.Prod
import WellDefinedMathlib.Mathlib.Data.Nat.PrimeFin
import WellDefinedMathlib.Mathlib.Data.PNat.Notation
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Factorization.Defs`

Mirror of `Mathlib.Data.Nat.Factorization.Defs` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Data.Nat.Factorization.Defs`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.factorization (n : ℕ) : ℕ →₀ ℕ
--|   `n.factorization` is the finitely supported function `ℕ →₀ ℕ` mapping each prime factor of `n`
--|   to its multiplicity in `n`.
-- `Nat.factorization 0 = 0` is not documented.
declare_well_defined (n : ℕ) : n.factorization if n ≠ 0

--| def Nat.factorizationEquiv : ℕ+ ≃ { f // ∀ p ∈ f.support, Nat.Prime p }
--|   The equiv between `ℕ+` and `ℕ →₀ ℕ` with support in the primes.
-- total

--| def Nat.factorizationLCMLeft (a b : ℕ) : ℕ
--|   If `a = ∏ pᵢ ^ nᵢ` and `b = ∏ pᵢ ^ mᵢ`, then `factorizationLCMLeft = ∏ pᵢ ^ kᵢ`, where `kᵢ =
--|   nᵢ` if `mᵢ ≤ nᵢ` and `0` otherwise. Note that the product is over the divisors of `lcm a b`,
--|   so if one of `a` or `b` is `0` then the result is `1`.
-- Questionable: `1` if `a` or `b` is `0` is documented: `0` has no
-- factorization.
declare_well_defined (a b : ℕ) : Nat.factorizationLCMLeft a b if [a ≠ 0, b ≠ 0]

--| def Nat.factorizationLCMRight (a b : ℕ) : ℕ
--|   If `a = ∏ pᵢ ^ nᵢ` and `b = ∏ pᵢ ^ mᵢ`, then `factorizationLCMRight = ∏ pᵢ ^ kᵢ`, where `kᵢ =
--|   mᵢ` if `nᵢ < mᵢ` and `0` otherwise. Note that the product is over the divisors of `lcm a b`,
--|   so if one of `a` or `b` is `0` then the result is `1`.
--|
--|   Note that `factorizationLCMRight a b` is *not* `factorizationLCMLeft b a`: the difference is
--|   that in `factorizationLCMLeft a b` there are the primes whose exponent in `a` is bigger or
--|   equal than the exponent in `b`, while in `factorizationLCMRight a b` there are the primes
--|   …
-- Questionable: `1` if `a` or `b` is `0` is documented: `0` has no
-- factorization.
declare_well_defined (a b : ℕ) : Nat.factorizationLCMRight a b if [a ≠ 0, b ≠ 0]

/-! ## Tags of operations not declared in this module -/
