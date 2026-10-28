import LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Data.Finset.Card
import WellDefinedMathlibNew.Mathlib.Data.Nat.Find

/-!
# Well-definedness tags for `LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width`

Mirror of `LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`LiveLeanTriathlonSorry.Mathlib.Order.Antichain.Width`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def PartialOrder.width.{u} {P : Type u} [PartialOrder P] (S : Finset P) : ℕ
-- The largest antichain in `S`: `findGreatest` up to `S.card`, which bounds every antichain of `S`
-- (`width_spec`), and the empty antichain gives `0`.
-- port: `for body` + `well_defined_iff` in the old design; here the simplified conditions are trusted.
declare_well_defined trusted {P : Type*} [PartialOrder P] (S : Finset P) : PartialOrder.width S if
    []

/-! ## Tags of operations not declared in this module -/
