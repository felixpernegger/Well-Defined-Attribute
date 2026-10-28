import Mathlib.Data.Finset.Attach
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Multiset.MapFold
import WellDefinedOldMathlib.Mathlib.Logic.Embedding.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Attach`

Mirror of `Mathlib.Data.Finset.Attach` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Finset.Attach`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.attach.{u_1} {α : Type u_1} (s : Finset α) : Finset ↥s
--|   `attach s` takes the elements of `s` and forms a new set of elements of the subtype `{x // x ∈
--|   s}`.
-- total

/-! ## Tags of operations not declared in this module -/
