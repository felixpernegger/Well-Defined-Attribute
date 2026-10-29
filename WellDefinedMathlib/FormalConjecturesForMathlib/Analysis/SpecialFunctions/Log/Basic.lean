module

public import FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic
import all FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic`

Mirror of `FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.iteratedLog (x : ℝ) : ℕ
--|   The iterated logarithm of `x` is the number of times the natural logarithm must be iteratively
--|   applied before the result is less than or equal to `1`. Reference:
--|   https://en.wikipedia.org/wiki/Iterated_logarithm
-- The `sInf` is over a nonempty set: the iterates of `Real.log` drop to `≤ 1` for every `x`
-- (a limit `L > 1` would satisfy `Real.log L = L`); `0` for `x ≤ 1` is the honest count.
-- total

--| def Nat.iteratedLog (b : ℕ) : ℕ → ℕ
--|   The iterated logarithm of a natural number in base `b`: the number of times `Nat.log b` must
--|   be iteratively applied to `n` before the result is at most `1`.
-- For `b ≤ 1`, `Nat.log b m` is the junk `0`, so the count is `1` for every `n ≥ 2`; there is
-- no logarithm in such a base. For `n ≤ 1` the value `0` is honest in any base.
declare_well_defined (b n : ℕ) : Nat.iteratedLog b n if 1 < b ∨ n ≤ 1

/-! ## Tags of operations not declared in this module -/
