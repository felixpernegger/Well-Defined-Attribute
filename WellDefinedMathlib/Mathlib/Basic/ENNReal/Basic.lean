module

public import Mathlib.Basic.ENNReal.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Basic.NNReal.Defs

/-!
# Well-definedness tags for `Mathlib.Basic.ENNReal.Basic`

The tags that can first be stated in `Mathlib.Basic.ENNReal.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ENNReal.toNNReal : ENNReal → NNReal
--|   `toNNReal x` returns `x` if it is real, otherwise 0.
-- Questionable: `toNNReal ∞ = 0` is documented, but `∞` is not a real number.
declare_well_defined (x : ENNReal) : x.toNNReal if x ≠ ⊤

--| def ENNReal.toReal (a : ENNReal) : ℝ
--|   `toReal x` returns `x` if it is real, `0` otherwise.
-- Questionable: `toReal ∞ = 0` is documented, but `∞` is not a real number.
declare_well_defined (x : ENNReal) : x.toReal if x ≠ ⊤

--| def ENNReal.ofReal (r : ℝ) : ENNReal
--|   `ofReal x` returns `x` if it is nonnegative, `0` otherwise.
-- Questionable: `ofReal x = 0` for negative `x` is documented: a clamp, as `Nat.floor`.
declare_well_defined (x : ℝ) : ENNReal.ofReal x if 0 ≤ x

/-! ## Tags of operations not declared in this module -/

-- Questionable: truncated subtraction is documented, and `∞ - ∞ = 0` (as `ℕ∞`).
declare_well_defined (a b : ENNReal) : a - b if [b ≤ a, b ≠ ⊤]

-- Questionable: `0 / 0 = 0` and `∞ / ∞ = 0` (via `∞⁻¹ = 0`, `0 * ∞ = 0`) are indeterminate
-- forms; `a / 0 = ∞` for `a ≠ 0` is the honest extended value.
declare_well_defined (a b : ENNReal) : a / b if [a = 0 → b ≠ 0, a = ⊤ → b ≠ ⊤]

-- Overtagging fix: `ℝ≥0∞` is a complete lattice: `sSup`, `sInf`, `iSup` and `iInf` of all sets and
-- families are meaningful (`sSup ∅ = ⊥`), so the generic conditionally-complete tags do not apply.
declare_well_defined (s : Set ENNReal) : sSup s if []
declare_well_defined (s : Set ENNReal) : sInf s if []
declare_well_defined {ι : Sort*} (f : ι → ENNReal) : iSup f if []
declare_well_defined {ι : Sort*} (f : ι → ENNReal) : iInf f if []
