import FormalConjecturesForMathlib.NumberTheory.NormalNumber
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Basic.ENNReal.Basic
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.NormalNumber`

Mirror of `FormalConjecturesForMathlib.NumberTheory.NormalNumber` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.NormalNumber`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def NormalNumber.digitSeq (b : ℕ) (x : ℝ) (n : ℕ) : ℕ
--|   The `n`-th digit (0-indexed) after the radix point in the base-`b` expansion of `x`.
--|
--|   Concretely, `digitSeq b x n = ⌊b^(n+1) * {x}⌋ mod b`, where `{x}` denotes the fractional part
--|   of `x`.
-- Questionable: the digits of `Int.fract x` are documented; for negative `x` they
-- are not the digits after the radix point of `x` (`-0.3` gives `7, 0, …`). Undocumented: bases
-- `0` and `1` (all digits `0`), which are no bases, as for `Nat.digits`.
declare_well_defined trusted (b : ℕ) (x : ℝ) (n : ℕ) : NormalNumber.digitSeq b x n if [2 ≤ b, 0 ≤ x]

--| def NormalNumber.IsSimplyNormalInBase (b : ℕ) (x : ℝ) : Prop
--|   A real number `x` is *simply normal in base* `b` if every digit `d < b` appears with
--|   asymptotic frequency `1 / b` in the base-`b` fractional expansion of `x`.
-- total

--| def NormalNumber.IsNormalInBase (b : ℕ) (x : ℝ) : Prop
--|   A real number `x` is *normal in base* `b` if every string `w` of `k` digits `< b` appears with
--|   asymptotic frequency `1 / b ^ k` in the base-`b` fractional expansion of `x`, that is, the
--|   proportion of positions `i < n` at which `w` occurs tends to `1 / b ^ k`.
-- total

--| def NormalNumber.IsAbsolutelyNormal (x : ℝ) : Prop
--|   A real number `x` is *absolutely normal* if it is normal in every integer base `b ≥ 2`.
-- total

/-! ## Tags of operations not declared in this module -/
