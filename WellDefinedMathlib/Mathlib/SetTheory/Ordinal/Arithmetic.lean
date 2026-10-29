module

public import Mathlib.SetTheory.Ordinal.Arithmetic
import all Mathlib.SetTheory.Ordinal.Arithmetic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.Basic

/-!
# Well-definedness tags for `Mathlib.SetTheory.Ordinal.Arithmetic`

Mirror of `Mathlib.SetTheory.Ordinal.Arithmetic` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Ordinal.Arithmetic`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Ordinal.limitRecOn.{u_4, u_5} {motive : Ordinal.{u_5} → Sort u_4} (o : Ordinal.{u_5})
--|    (zero : motive 0) (add_one : (o : Ordinal.{u_5}) → motive o → motive (o + 1))
--|    (limit :
--|      (o : Ordinal.{u_5}) →
--|        Order.IsSuccLimit o → ((o' : Ordinal.{u_5}) → o' < o → motive o') → motive o) :
--|    motive o
--|   Limit induction on ordinals: if one can prove a property by induction at successor ordinals
--|   and at limit ordinals, then it holds for all ordinals.
--|
--|   Note that this is just a special (though sometimes convenient) case of the more general well-
--|   founded recursion `WellFoundedLT.fix`.
-- total

--| instance Ordinal.orderTopToTypeSucc.{u_4} (o : Ordinal.{u_4}) : OrderTop (Order.succ o).ToType

--| def Ordinal.pred.{u_4} (o : Ordinal.{u_4}) : Ordinal.{u_4}
--|   The ordinal predecessor of `a` is `b` if `a = succ b`, and `a` otherwise.
-- Questionable: `pred a = a` for limit ordinals is documented, but they have no
-- predecessor.
declare_well_defined (a : Ordinal) : Ordinal.pred a if ∃ b, a = Order.succ b by
  · exact not_isMax b

--| def Ordinal.pred_succ_gi.{u_4} : GaloisInsertion Ordinal.pred Order.succ
--|   `Ordinal.pred` and `Order.succ` form a Galois insertion.
-- total

--| instance Ordinal.sub.{u_4} : Sub Ordinal.{u_4}

--| instance Ordinal.monoid.{u} : Monoid Ordinal.{u}

--| instance Ordinal.monoidWithZero.{u_4} : MonoidWithZero Ordinal.{u_4}

--| instance Ordinal.div.{u_4} : Div Ordinal.{u_4}

--| instance Ordinal.mod.{u_4} : Mod Ordinal.{u_4}

--| abbrev Cardinal.orderBotAleph0OrdToType.{u} : OrderBot Cardinal.aleph0.ord.ToType
--|   This can be made a local instance in order to get `⊥` in `Cardinal.aleph0.ord.ToType`.
-- total

/-! ## Tags of operations not declared in this module -/


-- Questionable: truncated subtraction (`a - b = 0` for `a < b`) is documented, as for
-- `ℕ`.
declare_well_defined (a b : Ordinal) : a - b if b ≤ a

-- `a / 0 = 0`, as for `ℕ`.
declare_well_defined (a b : Ordinal) : a / b if b ≠ 0 by
  · exact ⟨0, by simp⟩
  · refine ⟨a, fun x hx => ?_⟩
    have : b * x ≤ a := hx
    exact (Ordinal.le_mul_right x (pos_iff_ne_zero.2 h_wd)).trans this
