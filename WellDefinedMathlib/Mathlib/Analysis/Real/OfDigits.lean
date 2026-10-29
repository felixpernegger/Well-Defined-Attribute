module

public import Mathlib.Analysis.Real.OfDigits
import all Mathlib.Analysis.Real.OfDigits
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecificLimits.Normed

/-!
# Well-definedness tags for `Mathlib.Analysis.Real.OfDigits`

Mirror of `Mathlib.Analysis.Real.OfDigits` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Real.OfDigits`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.ofDigitsTerm {b : ℕ} (digits : ℕ → Fin b) : ℕ → ℝ
--|   `ofDigits` takes a sequence of digits `(d₀, d₁, ...)` in base `b` and returns the real number
--|   `0.d₀d₁d₂... = ∑ᵢ(dᵢ/bⁱ)`. This auxiliary definition `ofDigitsTerm` sends the sequence to the
--|   function sending `i` to `dᵢ/bⁱ`.
-- `dᵢ / b ^ (i + 1)`; `b ≠ 0` since `Fin b` is inhabited.
-- total

--| def Real.ofDigits {b : ℕ} (digits : ℕ → Fin b) : ℝ
--|   `ofDigits d` is the real number `0.d₀d₁d₂...` in base `b`. We allow repeating representations
--|   like `0.999...` here.
-- The series always converges (`summable_ofDigitsTerm`).
-- total

--| def Real.digits (x : ℝ) (b : ℕ) [NeZero b] : ℕ → Fin b
--|   Converts a real number `x` from the interval `[0, 1)` into sequence of its digits in base `b`.
-- The docstring restricts to `x ∈ [0, 1)`; outside, the digits of the fractional part
-- of `x` (up to clamping of `⌊⌋₊`) are junk (`ofDigits_digits` needs `x ∈ Set.Ico 0 1`).
-- trusted: false obligation, `Fin.ofNat` wraps `⌊x * b ^ (i + 1)⌋₊` mod `b` (needs `< b`, false for
-- `i ≥ 1`); the remainder mod `b` is exactly the digit, so the wrap is intended
declare_well_defined trusted (x : ℝ) (b : ℕ) [NeZero b] (i : ℕ) : Real.digits x b i if
    [0 ≤ x, x < 1]

/-! ## Tags of operations not declared in this module -/
