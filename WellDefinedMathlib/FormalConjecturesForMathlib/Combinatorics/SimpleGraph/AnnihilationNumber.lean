module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import WellDefinedMathlib.Mathlib.Data.DFinsupp.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.annihilationNumber.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   The annihilation number of a graph. This is the largest number of degrees that can be added
--|   together without going over the total number of edges of that graph.
-- Finite `sup`; the empty multiset is always a candidate.
-- total

--| def SimpleGraph.annihilationNumber'.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   Computes the annihilation number of a graph G.
--|
--|   It calculates the degree sequence, sorts it ascendingly, and finds the largest prefix length
--|   'k' (where `0 ≤ k ≤ |V(G)|`) such that the sum of the prefix is less than or equal to the sum
--|   of the corresponding suffix.
-- `getLast!` of a nonempty list (`k = 0` always qualifies).
-- total

/-! ## Tags of operations not declared in this module -/
