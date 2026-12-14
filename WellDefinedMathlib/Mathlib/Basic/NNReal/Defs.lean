module

public import Mathlib.Basic.NNReal.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Well-definedness tags for `Mathlib.Basic.NNReal.Defs`

The tags that can first be stated in `Mathlib.Basic.NNReal.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Real.toNNReal (r : ℝ) : NNReal
--|   Reinterpret a real number `r` as a non-negative real number. Returns `0` if `r < 0`.
-- Questionable: `toNNReal r = 0` for negative `r` is documented: a clamp, as
-- `ENNReal.ofReal`.
declare_well_defined (r : ℝ) : Real.toNNReal r if 0 ≤ r

/-! ## Tags of operations not declared in this module -/

-- `ℝ≥0` is a semifield, not a `DivisionRing`: `x / 0 = 0` and `0⁻¹ = 0` as in fields.
declare_well_defined (a b : NNReal) : a / b if b ≠ 0 by
  · exact_mod_cast h_wd

declare_well_defined (a : NNReal) : a⁻¹ if a ≠ 0 by
  · exact_mod_cast h_wd

-- Questionable: truncated subtraction (`a - b = 0` for `a < b`) is documented, as for `ℕ`.
declare_well_defined (a b : NNReal) : a - b if b ≤ a
