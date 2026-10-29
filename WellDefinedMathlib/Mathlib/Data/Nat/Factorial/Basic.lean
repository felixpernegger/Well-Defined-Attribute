module

public import Mathlib.Data.Nat.Factorial.Basic
import all Mathlib.Data.Nat.Factorial.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.IsEmpty.Defs
public import WellDefinedMathlib.Mathlib.Logic.Function.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Factorial.Basic`

Mirror of `Mathlib.Data.Nat.Factorial.Basic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Data.Nat.Factorial.Basic`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.factorial : ℕ → ℕ
--|   `Nat.factorial n` is the factorial of `n`.
-- total

--| def Nat.ascFactorial (n : ℕ) : ℕ → ℕ
--|   `n.ascFactorial k = n (n + 1) ⋯ (n + k - 1)`. This is closely related to `ascPochhammer`, but
--|   much less general.
-- total

--| def Nat.descFactorial (n : ℕ) : ℕ → ℕ
--|   `n.descFactorial k = n! / (n - k)!` (as seen in `Nat.descFactorial_eq_div`), but implemented
--|   recursively to allow for "quick" computation when using `norm_num`. This is closely related to
--|   `descPochhammer`, but much less general.
-- total

--| def Nat.ascFactorialBinary (n k : ℕ) : ℕ
--|   `ascFactorial` implemented using binary splitting.
--|
--|   While this still performs the same number of multiplications, the big-integer operands to each
--|   are much smaller.
-- total

--| def Nat.factorialBinarySplitting (n : ℕ) : ℕ
--|   Factorial implemented using binary splitting.
--|
--|   While this still performs the same number of multiplications, the big-integer operands to each
--|   are much smaller.
-- total

--| def Nat.descFactorialBinary (n k : ℕ) : ℕ
--|   `descFactorial` implemented using binary splitting.
-- total

/-! ## Tags of operations not declared in this module -/
