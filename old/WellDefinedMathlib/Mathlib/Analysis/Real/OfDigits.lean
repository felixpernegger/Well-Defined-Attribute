import Mathlib.Analysis.Real.OfDigits
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
import WellDefinedMathlib.Mathlib.Basic.Real.ENatENNReal
import WellDefinedMathlib.Mathlib.Data.EReal.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedMathlib.Mathlib.Data.Set.Card
import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Real.OfDigits`

Mirror of `Mathlib.Analysis.Real.OfDigits` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Analysis.Real.OfDigits`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
declare_well_defined (x : ℝ) (b : ℕ) [NeZero b] (i : ℕ) : Real.digits x b i if [0 ≤ x, x < 1]

/-! ## Tags of operations not declared in this module -/
