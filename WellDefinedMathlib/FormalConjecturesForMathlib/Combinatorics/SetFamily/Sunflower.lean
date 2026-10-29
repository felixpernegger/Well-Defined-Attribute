module

public import FormalConjecturesForMathlib.Combinatorics.SetFamily.Sunflower
import all FormalConjecturesForMathlib.Combinatorics.SetFamily.Sunflower
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SetFamily.Sunflower`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SetFamily.Sunflower` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SetFamily.Sunflower`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsSunflowerWithKernel.{u_1} {α : Type u_1} (F : Set (Set α)) (S : Set α) : Prop
--|   A sunflower `F` with kernel `S` is a collection of sets in which all possible distinct pairs
--|   of sets share the same intersection `S`.
-- total

--| def IsSunflower.{u_1} {α : Type u_1} (F : Set (Set α)) : Prop
--|   A sunflower `F` is a collection of sets in which all possible distinct pairs of sets share the
--|   same intersection.
-- total

/-! ## Tags of operations not declared in this module -/
