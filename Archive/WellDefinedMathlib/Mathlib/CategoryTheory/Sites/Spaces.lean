import Mathlib.CategoryTheory.Sites.Spaces
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlib.Mathlib.CategoryTheory.Sites.Grothendieck
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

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
