import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Analysis.Convex.Gauge
import WellDefinedOldMathlib.Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Well-definedness tags for `Mathlib.Analysis.Convex.DoublyStochasticMatrix`

Mirror of `Mathlib.Analysis.Convex.DoublyStochasticMatrix` (see `Archive/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.Convex.DoublyStochasticMatrix`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def doublyStochastic.{u_3, u_4} (R : Type u_3) (n : Type u_4) [Fintype n] [DecidableEq n]
--|    [Semiring R] [PartialOrder R] [IsOrderedRing R] : Submonoid (Matrix n n R)
--|   A square matrix is doubly stochastic iff all entries are nonnegative, and left or right
--|   multiplication by the vector of all 1s gives the vector of all 1s.
-- total

/-! ## Tags of operations not declared in this module -/
