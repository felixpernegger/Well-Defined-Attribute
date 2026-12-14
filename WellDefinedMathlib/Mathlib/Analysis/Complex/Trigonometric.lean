module

public import Mathlib.Analysis.Complex.Trigonometric
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `Mathlib.Analysis.Complex.Trigonometric`

The tags that can first be stated in `Mathlib.Analysis.Complex.Trigonometric` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Complex.tan (z : ℂ) : ℂ
--|   The complex tangent function, defined as `sin z / cos z`
declare_well_defined (z : ℂ) : Complex.tan z if Complex.cos z ≠ 0

--| def Complex.cot (z : ℂ) : ℂ
--|   The complex cotangent function, defined as `cos z / sin z`
declare_well_defined (z : ℂ) : Complex.cot z if Complex.sin z ≠ 0

--| def Complex.tanh (z : ℂ) : ℂ
--|   The complex hyperbolic tangent function, defined as `sinh z / cosh z`
-- `cosh` has complex zeros (`π i / 2`).
declare_well_defined (z : ℂ) : Complex.tanh z if Complex.cosh z ≠ 0

--| def Real.tan (x : ℝ) : ℝ
--|   The real tangent function, defined as the real part of the complex tangent
declare_well_defined (x : ℝ) : Real.tan x if Real.cos x ≠ 0 by
  · rw [← Complex.ofReal_cos]; exact_mod_cast h_wd

--| def Real.cot (x : ℝ) : ℝ
--|   The real cotangent function, defined as the real part of the complex cotangent
declare_well_defined (x : ℝ) : Real.cot x if Real.sin x ≠ 0 by
  · rw [← Complex.ofReal_sin]; exact_mod_cast h_wd

/-! ## Tags of operations not declared in this module -/
