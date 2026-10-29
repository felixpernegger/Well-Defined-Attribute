module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`

Mirror of `Mathlib.Analysis.SpecialFunctions.BinaryEntropy` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Real.binEntropy (p : ℝ) : ℝ
--|   The [binary entropy function](https://en.wikipedia.org/wiki/Binary_entropy_function)
--|   `binEntropy p := - p * log p - (1-p) * log (1 - p)` is the Shannon entropy of a Bernoulli
--|   random variable with success probability `p`.
-- The entropy of a Bernoulli variable with success probability `p`; outside `[0, 1]` the
-- value only comes from `log x = log |x|` (module docstring).
-- trusted: false obligation, `Real.log p⁻¹` needs `p ≠ 0` (and `1 - p ≠ 0`), but the endpoints `p =
-- 0, 1` are the honest continuous extension
declare_well_defined trusted (p : ℝ) : Real.binEntropy p if [0 ≤ p, p ≤ 1]

--| def Real.qaryEntropy (q : ℕ) (p : ℝ) : ℝ
--|   Shannon q-ary Entropy function (measured in Nats, i.e., using natural logs).
--|
--|   It's the Shannon entropy of a random variable with possible outcomes `{1, ..., q}` where
--|   outcome `1` has probability `1 - p` and all other outcomes are equally likely.
--|
--|   The usual domain of definition is `p ∈ [0,1]`, i.e., input is a probability.
--|
--|   This is a generalization of the binary entropy function `binEntropy`.
-- Questionable: "the usual domain of definition is `p ∈ [0,1]`" (docstring); `2 ≤ q`
-- is added: there are no outcomes besides `1` for `q ≤ 1` (`log (q - 1 : ℤ)` is the junk `log 0`
-- or `log (-1)`). Only `q = 1, p = 0` is honest among the excluded cases.
declare_well_defined (q : ℕ) (p : ℝ) : Real.qaryEntropy q p if [0 ≤ p, p ≤ 1, 2 ≤ q] by
  · have : (2 : ℝ) ≤ q := by exact_mod_cast h_wd_3
    push_cast
    linarith

/-! ## Tags of operations not declared in this module -/
