import Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Data.Finset.Max
import WellDefinedMathlibNew.Mathlib.Data.Finset.Powerset
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Nat.Bits
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Well-definedness tags for `Mathlib.Order.Filter.Cofinite`

Mirror of `Mathlib.Order.Filter.Cofinite` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.Filter.Cofinite`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Filter.cofinite.{u_2} {α : Type u_2} : Filter α
--|   The cofinite filter is the filter of subsets whose complements are finite.
-- total

/-! ## Tags of operations not declared in this module -/
