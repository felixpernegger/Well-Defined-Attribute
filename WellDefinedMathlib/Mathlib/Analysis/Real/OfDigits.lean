module

public import Mathlib.Analysis.Real.OfDigits
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed

/-!
# Well-definedness tags for `Mathlib.Analysis.Real.OfDigits`

The tags that can first be stated in `Mathlib.Analysis.Real.OfDigits` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.digits (x : ℝ) (b : ℕ) [NeZero b] : ℕ → Fin b
--|   Converts a real number `x` from the interval `[0, 1)` into sequence of its digits in base `b`.
-- The docstring restricts to `x ∈ [0, 1)`; outside, the digits of the fractional part
-- of `x` (up to clamping of `⌊⌋₊`) are junk (`ofDigits_digits` needs `x ∈ Set.Ico 0 1`).
-- trusted: false obligation, `Fin.ofNat` wraps `⌊x * b ^ (i + 1)⌋₊` mod `b` (needs `< b`, false for
-- `i ≥ 1`); the remainder mod `b` is exactly the digit, so the wrap is intended
declare_well_defined trusted (x : ℝ) (b : ℕ) [NeZero b] (i : ℕ) : Real.digits x b i if
    [0 ≤ x, x < 1]

/-! ## Tags of operations not declared in this module -/
