module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degeneracy`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.neighborsWithin.{u_1} {V : Type u_1} (H : SimpleGraph V) (s : Finset V)
--|    (v : V) : Finset V
--|   The neighbours of `v` lying inside `s`.
-- total

--| def SimpleGraph.IsDegenerate.{u_1} {V : Type u_1} (H : SimpleGraph V) (r : ℕ) : Prop
--|   `H` is `r`-degenerate when every induced subgraph has a vertex of degree at most `r`, that is,
--|   every nonempty vertex set contains a vertex with at most `r` neighbours inside it.
-- total

/-! ## Tags of operations not declared in this module -/
