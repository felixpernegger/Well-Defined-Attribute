module

public import FormalConjecturesForMathlib.NumberTheory.NormalNumber
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.NormalNumber`

The tags that can first be stated in `FormalConjecturesForMathlib.NumberTheory.NormalNumber` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def NormalNumber.digitSeq (b : ℕ) (x : ℝ) (n : ℕ) : ℕ
--|   The `n`-th digit (0-indexed) after the radix point in the base-`b` expansion of `x`.
--|
--|   Concretely, `digitSeq b x n = ⌊b^(n+1) * {x}⌋ mod b`, where `{x}` denotes the fractional part
--|   of `x`.
-- Questionable: the digits of `Int.fract x` are documented; for negative `x` they
-- are not the digits after the radix point of `x` (`-0.3` gives `7, 0, …`). Undocumented: bases
-- `0` and `1` (all digits `0`), which are no bases, as for `Nat.digits`.
declare_well_defined (b : ℕ) (x : ℝ) (n : ℕ) : NormalNumber.digitSeq b x n if [2 ≤ b, 0 ≤ x] by
  · exact mul_nonneg (by positivity) (Int.fract_nonneg x)

/-! ## Tags of operations not declared in this module -/
