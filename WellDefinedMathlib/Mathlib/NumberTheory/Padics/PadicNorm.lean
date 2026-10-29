module

public import Mathlib.NumberTheory.Padics.PadicNorm
import all Mathlib.NumberTheory.Padics.PadicNorm
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Mathlib.Data.Nat.Choose.Central
public import WellDefinedMathlib.Mathlib.Data.Nat.Digits.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Factorization.Defs
public import WellDefinedMathlib.Mathlib.NumberTheory.Divisors

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Padics.PadicNorm`

Mirror of `Mathlib.NumberTheory.Padics.PadicNorm` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.NumberTheory.Padics.PadicNorm`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def padicNorm (p : ℕ) (q : ℚ) : ℚ
--|   If `q ≠ 0`, the `p`-adic norm of a rational `q` is `p ^ (-padicValRat p q)`. If `q = 0`, the
--|   `p`-adic norm of `q` is `0`.
-- `0` at `q = 0` and `p ^ (-padicValRat p q)` otherwise, as documented: `0` is the honest norm
-- of `0`, and the formula is meaningful for every `p` (it is an absolute value only for prime `p`,
-- as `ZMod.cast` is a ring map only sometimes; for `p = 1` it is `1`, whatever the valuation).
-- total

/-! ## Tags of operations not declared in this module -/
