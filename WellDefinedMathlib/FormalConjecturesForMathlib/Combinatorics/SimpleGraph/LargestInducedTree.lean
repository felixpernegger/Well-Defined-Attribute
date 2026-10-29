import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.largestInducedTreeSize.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`. A
--|   tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree.
-- `sSup` in `ℕ`: junk `0` if induced trees of unbounded size exist, which needs infinitely
-- many vertices (`Fintype α` is not part of the signature). `Finite α` is a sufficient
-- condition. (Without vertices the set is empty and `0` is honest.)
-- trusted: false obligation, the set of induced trees is nonempty only for a nonempty vertex type,
-- `Finite α` allows `α` empty
declare_well_defined trusted {α : Type*} (G : SimpleGraph α) :
  SimpleGraph.largestInducedTreeSize G if Finite α

/-! ## Tags of operations not declared in this module -/
