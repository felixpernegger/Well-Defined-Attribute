module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.Cycle.edges.{u_1} {V : Type u_1} {G : SimpleGraph V} (c : G.Cycle) :
--|    List (Sym2 V)
--|   The edges a cycle traverses.
-- total

--| def SimpleGraph.Cycle.length.{u_1} {V : Type u_1} {G : SimpleGraph V} (c : G.Cycle) : ℕ
--|   The length of a cycle, its number of edges.
-- total

--| def SimpleGraph.IsBridgeless.{u_1} {V : Type u_1} (G : SimpleGraph V) : Prop
--|   `G` is bridgeless if none of its edges is a bridge.
-- total

/-! ## Tags of operations not declared in this module -/
