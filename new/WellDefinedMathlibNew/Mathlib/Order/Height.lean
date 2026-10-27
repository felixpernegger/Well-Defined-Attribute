import Mathlib.Order.Height
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Data.ENat.Lattice
import WellDefinedMathlibNew.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `Mathlib.Order.Height`

Mirror of `Mathlib.Order.Height` (see `new/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Order.Height`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Set.chainHeight.{u_1} {α : Type u_1} (s : Set α) (r : α → α → Prop) : ℕ∞
--|   The maximal length of a chain in a set `s` with relation `r`.
-- The supremum of the cardinalities of chains in the complete lattice `ℕ∞` (`⊤` for unbounded
-- chains, `0` for the empty set, `chainHeight_of_isEmpty`): honest.
-- total

/-! ## Tags of operations not declared in this module -/
