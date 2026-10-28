import FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Data.Finset.Attach
import WellDefinedOldMathlib.Mathlib.Data.Finset.Erase
import WellDefinedOldMathlib.Mathlib.Data.Finset.Filter
import WellDefinedOldMathlib.Mathlib.Data.Finset.Range

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.HasPropertyB.{u_1} {α : Type u_1} (F : Finset (Finset α)) : Prop
--|   A family `F` of finite sets has **property B** (equivalently, chromatic number `2`) if there
--|   is a `2`-colouring of the ground set under which no member of `F` is monochromatic.
-- total

/-! ## Tags of operations not declared in this module -/
