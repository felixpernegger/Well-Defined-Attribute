import LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Finset.Card
import WellDefinedOldMathlib.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def PartialOrder.width.{u} {P : Type u} [PartialOrder P] (S : Finset P) : ℕ
-- The largest antichain in `S`: `findGreatest` up to `S.card`, which bounds every antichain of `S`
-- (`width_spec`), and the empty antichain gives `0`.
declare_well_defined {P : Type*} [PartialOrder P] (S : Finset P) : PartialOrder.width S for body
well_defined_iff {P : Type*} [PartialOrder P] (S : Finset P) : PartialOrder.width S if [] := by
  intro P _ S
  unfold PartialOrder.width.WellDefinedAt
  exact iff_true_intro ⟨0, Nat.zero_le _, ∅, Finset.empty_subset _, by simp, rfl⟩

/-! ## Tags of operations not declared in this module -/
