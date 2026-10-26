import Mathlib.CategoryTheory.Sites.Spaces
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Group.Finset.Defs
import WellDefinedMathlibNew.Mathlib.CategoryTheory.Sites.Grothendieck
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Sites.Spaces`

Mirror of `Mathlib.CategoryTheory.Sites.Spaces` (see `old/scripts/mirror.py`). The imports and the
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
