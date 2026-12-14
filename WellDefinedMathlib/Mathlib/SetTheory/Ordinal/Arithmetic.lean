module

public import Mathlib.SetTheory.Ordinal.Arithmetic
import all Mathlib.SetTheory.Ordinal.Arithmetic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.SetTheory.Ordinal.Arithmetic`

The tags that can first be stated in `Mathlib.SetTheory.Ordinal.Arithmetic` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Ordinal.pred.{u_4} (o : Ordinal.{u_4}) : Ordinal.{u_4}
--|   The ordinal predecessor of `a` is `b` if `a = succ b`, and `a` otherwise.
-- Questionable: `pred a = a` for limit ordinals is documented, but they have no
-- predecessor.
declare_well_defined (a : Ordinal) : Ordinal.pred a if ∃ b, a = Order.succ b by
  · exact not_isMax b

/-! ## Tags of operations not declared in this module -/


-- Questionable: truncated subtraction (`a - b = 0` for `a < b`) is documented, as for
-- `ℕ`.
declare_well_defined (a b : Ordinal) : a - b if b ≤ a

-- `a / 0 = 0`, as for `ℕ`.
declare_well_defined (a b : Ordinal) : a / b if b ≠ 0 by
  · refine ⟨a, fun x hx => ?_⟩
    have : b * x ≤ a := hx
    exact (Ordinal.le_mul_right x (pos_iff_ne_zero.2 h_wd)).trans this
