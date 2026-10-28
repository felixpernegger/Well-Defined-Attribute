import Mathlib.CategoryTheory.Sites.Spaces
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedOldMathlib.Mathlib.CategoryTheory.Sites.Grothendieck
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Sites.Spaces`

Mirror of `Mathlib.CategoryTheory.Sites.Spaces` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.CategoryTheory.Sites.Spaces`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Opens.grothendieckTopology.{u} (T : Type u) [TopologicalSpace T] :
--|    CategoryTheory.GrothendieckTopology (TopologicalSpace.Opens T)
--|   The Grothendieck topology associated to a topological space.
-- total

--| def Opens.pretopology.{u} (T : Type u) [TopologicalSpace T] :
--|    CategoryTheory.Pretopology (TopologicalSpace.Opens T)
--|   The Grothendieck pretopology associated to a topological space.
-- total

/-! ## Tags of operations not declared in this module -/
