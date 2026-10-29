module

public import Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Prime.Defs`

Mirror of `Mathlib.Data.Nat.Prime.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Nat.Prime.Defs`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.Prime (p : ℕ) : Prop
--|   `Nat.Prime p` means that `p` is a prime number, that is, a natural number at least 2 whose
--|   only divisors are `p` and `1`. The theorem `Nat.prime_def` witnesses this description of a
--|   prime number.
-- total

--| def Nat.minFacAux (n : ℕ) : ℕ → ℕ
--|   If `n < k * k`, then `minFacAux n k = n`, if `k | n`, then `minFacAux n k = k`. Otherwise,
--|   `minFacAux n k = minFacAux n (k+2)` using well-founded recursion. If `n` is odd and `1 < n`,
--|   then `minFacAux n 3` is the smallest prime factor of `n`.
--|
--|   This definition is by well-founded recursion, so `rfl` or `decide` cannot be used. One can use
--|   `norm_num` to prove `Nat.prime n` for small `n`.
-- skip: implementation detail of `Nat.minFac`

--| def Nat.minFac (n : ℕ) : ℕ
--|   Returns the smallest prime factor of `n ≠ 1`.
declare_well_defined (n : ℕ) : Nat.minFac n if [n ≠ 1]

--| def Nat.decidablePrime' (p : ℕ) : Decidable (Nat.Prime p)
--|   This definition is faster in the virtual machine than `decidablePrime`, but slower in the
--|   kernel.
-- total

--| def Nat.Primes : Type
--|   The type of prime numbers
-- total

--| instance Nat.Primes.coeNat : Coe Nat.Primes ℕ

--| instance Nat.monoid.primePow.{u_1} {α : Type u_1} [Monoid α] : Pow α Nat.Primes

/-! ## Tags of operations not declared in this module -/
