module

public import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import all FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.Nat.Log
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.Family

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph`

Mirror of `FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def OrdinalCardinalRamsey.{u} (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop
--|   This proposition asserts the ordinal Ramsey property `α → (β, c)²`.
--|
--|   It states that for any 2-coloring of the complete graph on the ordinal `α`, one of the
--|   following must hold:
--|   * There is a red clique which is order-isomorphic to `β`.
--|   * There is a blue clique of cardinality `c`.
-- total

/-! ## Tags of operations not declared in this module -/
