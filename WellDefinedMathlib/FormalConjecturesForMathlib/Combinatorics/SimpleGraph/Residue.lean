module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Mathlib.Data.Finset.Sort

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Residue`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.havelHakimiStep (s : List ℕ) : List ℕ
--|   Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence. Assumes
--|   the input list `s` is sorted descending. Removes the first element `d`, decrements the next
--|   `d` elements by 1, and re-sorts the list descending.
--|
--|   Note: when `s` is the list of vertices arising from a simple graph, if the first index is `s`
--|   then the degree list always has length at least `s+1` so this makes sense.
-- skip: helper of `SimpleGraph.residue` (implementation detail)

--| def SimpleGraph.residueAux : List ℕ → ℕ
--|   Auxiliary function to calculate the residue recursively. Applies Havel-Hakimi steps until the
--|   sequence consists only of zeros or is empty. Defined by well-founded recursion on the list
--|   length (via `havelHakimiStep_length_cons`), so that it admits equational and inductive
--|   reasoning.
-- skip: auxiliary recursion of `SimpleGraph.residue` (implementation detail)

--| def SimpleGraph.residue.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   Computes the residue of a graph `G`, i.e. the number of zeros remaining after iteratively
--|   applying the Havel-Hakimi algorithm to the degree sequence until all remaining degrees are
--|   zero. Starts with the descending degree sequence and applies the Havel-Hakimi process.
-- A degree sequence is graphical, so the Havel-Hakimi process is honest.
-- total

/-! ## Tags of operations not declared in this module -/
