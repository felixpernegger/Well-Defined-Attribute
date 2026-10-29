module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Hypercube
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Hypercube
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Hypercube`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Hypercube` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Hypercube`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.hypercube (n : ℕ) : SimpleGraph (Fin n → Bool)
--|   `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
--|   vectors, and two vertices are adjacent when they differ in exactly one coordinate.
-- total

/-! ## Tags of operations not declared in this module -/
