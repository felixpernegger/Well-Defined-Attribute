module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.cycleLengths.{u_1} {α : Type u_1} (G : SimpleGraph α) : Set ℕ
--|   `G.cycleLengths` is the set of lengths of the cycles in `G`.
-- total

--| def SimpleGraph.oddCycleLengths.{u_1} {α : Type u_1} (G : SimpleGraph α) : Set ℕ
--|   `G.oddCycleLengths` is the set of lengths of odd cycles in `G`.
-- total

--| def SimpleGraph.circumference.{u_1} {α : Type u_1} (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   `circumference G` is the length of the longest cycle in `G`. It is `0` when `G` is acyclic.
-- Questionable: `0` for acyclic graphs is documented (Diestel's convention, and
-- `sSup ∅ = ⊥`), but there is no longest cycle. `Fintype α` is not an argument, so unbounded
-- cycle lengths of infinite graphs also give the `sSup` junk `0`.
declare_well_defined {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] :
  G.circumference if [G.cycleLengths.Nonempty, BddAbove G.cycleLengths]

/-! ## Tags of operations not declared in this module -/
