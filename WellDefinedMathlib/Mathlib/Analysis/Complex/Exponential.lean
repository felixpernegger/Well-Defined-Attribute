module

public import Mathlib.Analysis.Complex.Exponential
import all Mathlib.Analysis.Complex.Exponential
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Real.Sqrt
public import WellDefinedMathlib.Mathlib.Basic.Complex.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `Mathlib.Analysis.Complex.Exponential`

Mirror of `Mathlib.Analysis.Complex.Exponential` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Complex.Exponential`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.exp' (z : ℂ) : CauSeq ℂ fun x ↦ ‖x‖
--|   The Cauchy sequence consisting of partial sums of the Taylor series of the complex exponential
--|   function
-- total

--| def Complex.exp (z : ℂ) : ℂ
--|   The complex exponential function, defined via its Taylor series
-- total

--| def Real.exp (x : ℝ) : ℝ
--|   The real exponential function, defined as the real part of the complex exponential
-- total

--| def Complex.expMonoidHom : Multiplicative ℂ →* ℂ
--|   the exponential function as a monoid hom from `Multiplicative ℂ` to `ℂ`
-- total

--| def Real.expMonoidHom : Multiplicative ℝ →* ℝ
--|   the exponential function as a monoid hom from `Multiplicative ℝ` to `ℝ`
-- total

--| def Real.expNear (n : ℕ) (x r : ℝ) : ℝ
--|   A finite initial segment of the exponential series, followed by an arbitrary tail. For fixed
--|   `n` this is just a linear map w.r.t. `r`, and each map is a simple linear function of the
--|   previous (see `expNear_succ`), with `expNear n x r ⟶ exp x` as `n ⟶ ∞`, for any `r`.
-- total

/-! ## Tags of operations not declared in this module -/
