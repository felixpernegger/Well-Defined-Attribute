module

public import Mathlib.CategoryTheory.Sites.Spaces
import all Mathlib.CategoryTheory.Sites.Spaces
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.CategoryTheory.Sites.Grothendieck
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Sites.Spaces`

Mirror of `Mathlib.CategoryTheory.Sites.Spaces` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.CategoryTheory.Sites.Spaces`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
