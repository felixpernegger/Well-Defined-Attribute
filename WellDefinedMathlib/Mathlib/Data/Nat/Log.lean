module

public import Mathlib.Data.Nat.Log
import all Mathlib.Data.Nat.Log
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Operations
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Iterate

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Log`

Mirror of `Mathlib.Data.Nat.Log` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Nat.Log`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.log (b n : ℕ) : ℕ
--|   `log b n`, is the logarithm of natural number `n` in base `b`. It returns the largest `k : ℕ`
--|   such that `b^k ≤ n`, so if `b^k = n`, it returns exactly `k`.
-- The largest `k` with `b ^ k ≤ n`: there is none for `n = 0` (if `b ≠ 0`), and no largest
-- for `b ≤ 1`; the value is `0` in these cases.
declare_well_defined (b n : ℕ) : Nat.log b n if [1 < b, n ≠ 0]

--| def Nat.log.go (n : ℕ) : ℕ → ℕ → ℕ × ℕ
--|   An auxiliary definition for `Nat.log`.
--|
--|   For `b > 1`, `n ≠ 0`, `n < b ^ fuel`, `Nat.log.go n b fuel = (n / b ^ b.log n, b.log n)`.
-- skip: implementation detail of `Nat.log`

--| def Nat.clog (b n : ℕ) : ℕ
--|   `clog b n`, is the upper logarithm of natural number `n` in base `b`. It returns the smallest
--|   `k : ℕ` such that `n ≤ b^k`, so if `b^k = n`, it returns exactly `k`.
-- The least `k` with `n ≤ b ^ k`: there is none for `b ≤ 1 < n`, where the value is `0`.
declare_well_defined (b n : ℕ) : Nat.clog b n if 1 < b ∨ n ≤ 1

--| def Nat.clog.go (n : ℕ) : ℕ → ℕ → ℕ × ℕ
--|   An auxiliary definition for `Nat.clog`.
--|
--|   For `n > 1`, `b > 1`, `n ≤ b ^ fuel`, returns `(b ^ clog b n / n, clog b n - 1)`.
-- skip: implementation detail of `Nat.clog`

/-! ## Tags of operations not declared in this module -/
