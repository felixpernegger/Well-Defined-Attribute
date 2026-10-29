module

public import Mathlib.GroupTheory.Perm.Support
import all Mathlib.GroupTheory.Perm.Support
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.GroupTheory.Perm.Support`

Mirror of `Mathlib.GroupTheory.Perm.Support` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.GroupTheory.Perm.Support`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Equiv.Perm.Disjoint.{u_1} {α : Type u_1} (f g : Equiv.Perm α) : Prop
--|   Two permutations `f` and `g` are `Disjoint` if their supports are disjoint, i.e., every
--|   element is fixed either by `f`, or by `g`.
-- total

--| def Equiv.Perm.IsSwap.{u_1} {α : Type u_1} [DecidableEq α] (f : Equiv.Perm α) : Prop
--|   `f.IsSwap` indicates that the permutation `f` is a transposition of two elements.
-- total

--| def Equiv.Perm.support.{u_1} {α : Type u_1} [DecidableEq α] [Fintype α]
--|    (f : Equiv.Perm α) : Finset α
--|   The `Finset` of nonfixed points of a permutation.
-- total

/-! ## Tags of operations not declared in this module -/
