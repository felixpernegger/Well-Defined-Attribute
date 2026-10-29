module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.johnson (n k : ℕ) : SimpleGraph { s // s.card = k }
--|   The Johnson graph $J(n, k)$ has as vertices the $k$-subsets of an $n$-set. Two vertices are
--|   adjacent if their intersection has size $k - 1$.
-- total

/-! ## Tags of operations not declared in this module -/
