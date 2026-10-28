import Mathlib.Data.Finset.Erase
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Multiset.Filter

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Erase`

Mirror of `Mathlib.Data.Finset.Erase` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.Finset.Erase`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.erase.{u_1} {α : Type u_1} [DecidableEq α] (s : Finset α) (a : α) : Finset α
--|   `erase s a` is the set `s - {a}`, that is, the elements of `s` which are not equal to `a`.
-- total

/-! ## Tags of operations not declared in this module -/
