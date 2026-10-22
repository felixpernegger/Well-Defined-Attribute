import Mathlib.Analysis.Complex.Trigonometric
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `Mathlib.Analysis.Complex.Trigonometric`

Mirror of `Mathlib.Analysis.Complex.Trigonometric` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.Complex.Trigonometric`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Complex.sin (z : ℂ) : ℂ
--|   The complex sine function, defined via `exp`

--| def Complex.cos (z : ℂ) : ℂ
--|   The complex cosine function, defined via `exp`

--| def Complex.tan (z : ℂ) : ℂ
--|   The complex tangent function, defined as `sin z / cos z`
declare_well_defined (z : ℂ) : Complex.tan z if Complex.cos z ≠ 0

--| def Complex.cot (z : ℂ) : ℂ
--|   The complex cotangent function, defined as `cos z / sin z`

--| def Complex.sinh (z : ℂ) : ℂ
--|   The complex hyperbolic sine function, defined via `exp`

--| def Complex.cosh (z : ℂ) : ℂ
--|   The complex hyperbolic cosine function, defined via `exp`

--| def Complex.tanh (z : ℂ) : ℂ
--|   The complex hyperbolic tangent function, defined as `sinh z / cosh z`

--| def Real.sin (x : ℝ) : ℝ
--|   The real sine function, defined as the real part of the complex sine

--| def Real.cos (x : ℝ) : ℝ
--|   The real cosine function, defined as the real part of the complex cosine

--| def Real.tan (x : ℝ) : ℝ
--|   The real tangent function, defined as the real part of the complex tangent
declare_well_defined (x : ℝ) : Real.tan x if Real.cos x ≠ 0

--| def Real.cot (x : ℝ) : ℝ
--|   The real cotangent function, defined as the real part of the complex cotangent

--| def Real.sinh (x : ℝ) : ℝ
--|   The real hyperbolic sine function, defined as the real part of the complex hyperbolic sine

--| def Real.cosh (x : ℝ) : ℝ
--|   The real hyperbolic cosine function, defined as the real part of the complex hyperbolic cosine

--| def Real.tanh (x : ℝ) : ℝ
--|   The real hyperbolic tangent function, defined as the real part of the complex hyperbolic
--|   tangent

/-! ## Tags of operations not declared in this module -/
