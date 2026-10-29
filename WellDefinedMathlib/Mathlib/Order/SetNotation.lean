module

public import Mathlib.Order.SetNotation
import all Mathlib.Order.SetNotation
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Operations

/-!
# Well-definedness tags for `Mathlib.Order.SetNotation`

Mirror of `Mathlib.Order.SetNotation` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Order.SetNotation`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def iSup.{u, v} {α : Type u} {ι : Sort v} [SupSet α] (s : ι → α) : α
--|   Indexed supremum

--| def iInf.{u, v} {α : Type u} {ι : Sort v} [InfSet α] (s : ι → α) : α
--|   Indexed infimum

--| instance Set.instInfSet.{u} {α : Type u} : InfSet (Set α)

--| instance Set.instSupSet.{u} {α : Type u} : SupSet (Set α)

--| def Set.sInter.{u} {α : Type u} (S : Set (Set α)) : Set α
--|   Intersection of a set of sets.
-- total

--| def Set.sUnion.{u} {α : Type u} (S : Set (Set α)) : Set α
--|   Union of a set of sets.
-- total

--| def Set.iUnion.{u, v} {α : Type u} {ι : Sort v} (s : ι → Set α) : Set α
--|   Indexed union of a family of sets
-- total

--| def Set.iInter.{u, v} {α : Type u} {ι : Sort v} (s : ι → Set α) : Set α
--|   Indexed intersection of a family of sets
-- total

/-! ## Tags of operations not declared in this module -/
