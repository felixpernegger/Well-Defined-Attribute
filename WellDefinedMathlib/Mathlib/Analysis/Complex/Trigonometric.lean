module

public import Mathlib.Analysis.Complex.Trigonometric
import all Mathlib.Analysis.Complex.Trigonometric
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Complex.Exponential

/-!
# Well-definedness tags for `Mathlib.Analysis.Complex.Trigonometric`

Mirror of `Mathlib.Analysis.Complex.Trigonometric` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.Complex.Trigonometric`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.sin (z : ℂ) : ℂ
--|   The complex sine function, defined via `exp`
-- total

--| def Complex.cos (z : ℂ) : ℂ
--|   The complex cosine function, defined via `exp`
-- total

--| def Complex.tan (z : ℂ) : ℂ
--|   The complex tangent function, defined as `sin z / cos z`
declare_well_defined (z : ℂ) : Complex.tan z if Complex.cos z ≠ 0

--| def Complex.cot (z : ℂ) : ℂ
--|   The complex cotangent function, defined as `cos z / sin z`
declare_well_defined (z : ℂ) : Complex.cot z if Complex.sin z ≠ 0

--| def Complex.sinh (z : ℂ) : ℂ
--|   The complex hyperbolic sine function, defined via `exp`
-- total

--| def Complex.cosh (z : ℂ) : ℂ
--|   The complex hyperbolic cosine function, defined via `exp`
-- total

--| def Complex.tanh (z : ℂ) : ℂ
--|   The complex hyperbolic tangent function, defined as `sinh z / cosh z`
-- `cosh` has complex zeros (`π i / 2`).
declare_well_defined (z : ℂ) : Complex.tanh z if Complex.cosh z ≠ 0

--| def Real.sin (x : ℝ) : ℝ
--|   The real sine function, defined as the real part of the complex sine
-- total

--| def Real.cos (x : ℝ) : ℝ
--|   The real cosine function, defined as the real part of the complex cosine
-- total

--| def Real.tan (x : ℝ) : ℝ
--|   The real tangent function, defined as the real part of the complex tangent
declare_well_defined (x : ℝ) : Real.tan x if Real.cos x ≠ 0 by
  · rw [← Complex.ofReal_cos]; exact_mod_cast h_wd

--| def Real.cot (x : ℝ) : ℝ
--|   The real cotangent function, defined as the real part of the complex cotangent
declare_well_defined (x : ℝ) : Real.cot x if Real.sin x ≠ 0 by
  · rw [← Complex.ofReal_sin]; exact_mod_cast h_wd

--| def Real.sinh (x : ℝ) : ℝ
--|   The real hyperbolic sine function, defined as the real part of the complex hyperbolic sine
-- total

--| def Real.cosh (x : ℝ) : ℝ
--|   The real hyperbolic cosine function, defined as the real part of the complex hyperbolic cosine
-- total

--| def Real.tanh (x : ℝ) : ℝ
--|   The real hyperbolic tangent function, defined as the real part of the complex hyperbolic
--|   tangent
-- `Real.cosh` has no zeros.
-- total

/-! ## Tags of operations not declared in this module -/
