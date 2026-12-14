module

public import FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.LogDeriv
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Exponential
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic`

The tags that can first be stated in
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.iteratedLog (b : ℕ) : ℕ → ℕ
--|   The iterated logarithm of a natural number in base `b`: the number of times `Nat.log b` must
--|   be iteratively applied to `n` before the result is at most `1`.
-- For `b ≤ 1`, `Nat.log b m` is the junk `0`, so the count is `1` for every `n ≥ 2`; there is
-- no logarithm in such a base. For `n ≤ 1` the value `0` is honest in any base.
declare_well_defined (b n : ℕ) : Nat.iteratedLog b n if 1 < b ∨ n ≤ 1

/-! ## Tags of operations not declared in this module -/
