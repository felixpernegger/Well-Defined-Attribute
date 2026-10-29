module

public import FormalConjecturesForMathlib.NumberTheory.SmoothScale
import all FormalConjecturesForMathlib.NumberTheory.SmoothScale
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.Normed.Operator.Mul
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.NumberTheory.SmoothScale`

Mirror of `FormalConjecturesForMathlib.NumberTheory.SmoothScale` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.NumberTheory.SmoothScale`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def scaleL (n : ℕ) : ℝ
--|   The scale $L(n)=\exp(\sqrt{\log n\log\log n})$.
-- `log 0`, `log (log 1)` are junk and `log 2 * log (log 2) < 0` is clamped by `sqrt`;
-- from `n = 3` on (`log n > 1`) the formula is honest.
declare_well_defined (n : ℕ) : scaleL n if 3 ≤ n by
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h_wd
    linarith
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h_wd
    exact Real.log_pos (by linarith)
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h_wd
    have h1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have h6 : Real.exp (1 / 6) < 6 / 5 := by
        have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 6) (by norm_num) (by norm_num)
        norm_num at this ⊢
        linarith
      have e : Real.exp 1 = Real.exp (1 / 6) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have : Real.exp 1 < 3 := by
        rw [e]
        calc Real.exp (1 / 6) ^ 6 < (6 / 5 : ℝ) ^ 6 := by gcongr
          _ < 3 := by norm_num
      linarith
    exact mul_nonneg (by linarith) (Real.log_nonneg h1.le)

/-! ## Tags of operations not declared in this module -/
