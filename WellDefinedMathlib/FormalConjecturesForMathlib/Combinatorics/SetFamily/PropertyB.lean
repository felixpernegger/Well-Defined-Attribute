module

public import FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB
import all FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Attach
public import WellDefinedMathlib.Mathlib.Data.Finset.Erase
public import WellDefinedMathlib.Mathlib.Data.Finset.Filter
public import WellDefinedMathlib.Mathlib.Data.Finset.Range

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.HasPropertyB.{u_1} {α : Type u_1} (F : Finset (Finset α)) : Prop
--|   A family `F` of finite sets has **property B** (equivalently, chromatic number `2`) if there
--|   is a `2`-colouring of the ground set under which no member of `F` is monochromatic.
-- total

/-! ## Tags of operations not declared in this module -/
