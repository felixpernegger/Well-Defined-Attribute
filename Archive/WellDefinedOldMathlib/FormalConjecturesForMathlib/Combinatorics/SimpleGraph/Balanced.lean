import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Balanced
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Finite
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Balanced`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Balanced` (see
`Archive/scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Balanced`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.IsBalanced.{u_1} {V : Type u_1} [Fintype V] (G : SimpleGraph V) (D : ℝ)
--|    [DecidableRel G.Adj] : Prop
--|   We call a graph $D$-balanced (or $D$-almost-regular) if the maximum degree is at most $D$
--|   times the minimum degree.
-- total

/-! ## Tags of operations not declared in this module -/
