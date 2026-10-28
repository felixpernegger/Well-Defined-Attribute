import FormalConjecturesForMathlib.Combinatorics.YoungDiagram
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Basic
import WellDefinedOldMathlib.Mathlib.Data.Finset.Preimage

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.YoungDiagram`

Mirror of `FormalConjecturesForMathlib.Combinatorics.YoungDiagram` (see `Archive/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.YoungDiagram`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def YoungDiagram.Cell (μ : YoungDiagram) : Type
-- total

--| instance instFintypeCell (μ : YoungDiagram) : Fintype μ.Cell

--| def YoungDiagram.toSimpleGraph (μ : YoungDiagram) : SimpleGraph μ.Cell
--|   The simple graph of a Young diagram: two distinct cells are adjacent iff they lie in the same
--|   row or in the same column.
-- total

/-! ## Tags of operations not declared in this module -/
