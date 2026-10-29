module

public import FormalConjecturesForMathlib.Combinatorics.YoungDiagram
import all FormalConjecturesForMathlib.Combinatorics.YoungDiagram
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Preimage

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.YoungDiagram`

Mirror of `FormalConjecturesForMathlib.Combinatorics.YoungDiagram` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.YoungDiagram`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def YoungDiagram.Cell (μ : YoungDiagram) : Type
-- total

--| instance instFintypeCell (μ : YoungDiagram) : Fintype μ.Cell

--| def YoungDiagram.toSimpleGraph (μ : YoungDiagram) : SimpleGraph μ.Cell
--|   The simple graph of a Young diagram: two distinct cells are adjacent iff they lie in the same
--|   row or in the same column.
-- total

/-! ## Tags of operations not declared in this module -/
