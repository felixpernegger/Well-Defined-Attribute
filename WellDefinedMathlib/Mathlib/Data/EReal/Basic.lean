module

public import Mathlib.Data.EReal.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.ENNReal.Basic

/-!
# Well-definedness tags for `Mathlib.Data.EReal.Basic`

The tags that can first be stated in `Mathlib.Data.EReal.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def EReal.mul : EReal → EReal → EReal
--|   The multiplication on `EReal`. Our definition satisfies `0 * x = x * 0 = 0` for any `x`, and
--|   picks the only sensible value elsewhere.
-- Questionable: `0 * ±∞ = 0` is documented (as in measure theory), but it is an
-- indeterminate form.
declare_well_defined (x y : EReal) : EReal.mul x y if
  [x = 0 → y ≠ ⊤ ∧ y ≠ ⊥, y = 0 → x ≠ ⊤ ∧ x ≠ ⊥]

--| def EReal.toReal : EReal → ℝ
--|   The map from extended reals to reals sending infinities to zero.
-- Questionable: `±∞ ↦ 0` is documented, but `±∞` are not real numbers.
declare_well_defined (x : EReal) : x.toReal if [x ≠ ⊤, x ≠ ⊥]

--| def EReal.toENNReal (x : EReal) : ENNReal
--|   `x.toENNReal` returns `x` if it is nonnegative, `0` otherwise.
-- Questionable: `x.toENNReal = 0` for negative `x` is documented: a clamp.
declare_well_defined (x : EReal) : x.toENNReal if 0 ≤ x by
  · exact ne_bot_of_le_ne_bot (by simp) h_wd
  · exact EReal.toReal_nonneg h_wd

/-! ## Tags of operations not declared in this module -/

-- Questionable: `⊤ + ⊥ = ⊥` is documented (as `⊥` absorbing), but it is an indeterminate form.
declare_well_defined (a b : EReal) : a + b if [a = ⊤ → b ≠ ⊥, a = ⊥ → b ≠ ⊤]

-- Overtagging fix: `EReal` is a complete lattice: `sSup`, `sInf`, `iSup` and `iInf` of all sets and families are
-- meaningful (`sSup ∅ = ⊥`), so the generic conditionally-complete tags do not apply.
declare_well_defined (s : Set EReal) : sSup s if []
declare_well_defined (s : Set EReal) : sInf s if []
declare_well_defined {ι : Sort*} (f : ι → EReal) : iSup f if []
declare_well_defined {ι : Sort*} (f : ι → EReal) : iInf f if []
