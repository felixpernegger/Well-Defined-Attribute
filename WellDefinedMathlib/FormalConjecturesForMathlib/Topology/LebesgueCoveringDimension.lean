module

public import FormalConjecturesForMathlib.Topology.LebesgueCoveringDimension
import all FormalConjecturesForMathlib.Topology.LebesgueCoveringDimension
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Topology.LebesgueCoveringDimension`

Mirror of `FormalConjecturesForMathlib.Topology.LebesgueCoveringDimension` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Topology.LebesgueCoveringDimension`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def HasLebesgueCoveringDimensionLE.{u_1} (X : Type u_1) [TopologicalSpace X] (n : ℕ) :
--|    Prop
--|   A topological space `X` has Lebesgue covering dimension at most `n` if every finite open cover
--|   of `X` admits a finite open refinement in which no point of `X` is contained in more than `n +
--|   1` elements.
-- total

--| def HasLebesgueCoveringDimensionEq.{u_1} (X : Type u_1) [TopologicalSpace X] (n : ℕ) :
--|    Prop
--|   A topological space `X` has Lebesgue covering dimension exactly `n` if it has covering
--|   dimension at most `n` but not at most `n - 1`.
-- total

/-! ## Tags of operations not declared in this module -/
