import Mathlib.GroupTheory.SpecificGroups.Alternating
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finset.Sort
import WellDefinedMathlib.Mathlib.Data.Nat.Totient
import WellDefinedMathlib.Mathlib.Data.Sym.Sym2
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `Mathlib.GroupTheory.SpecificGroups.Alternating`

Mirror of `Mathlib.GroupTheory.SpecificGroups.Alternating` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.GroupTheory.SpecificGroups.Alternating`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def alternatingGroup.{u_1} (α : Type u_1) [Fintype α] [DecidableEq α] :
--|    Subgroup (Equiv.Perm α)
--|   The alternating group on a finite type, realized as a subgroup of `Equiv.Perm`. For $A_n$, use
--|   `alternatingGroup (Fin n)`.
-- total

--| instance alternatingGroup.instFintype.{u_1} (α : Type u_1) [Fintype α] [DecidableEq α] :
--|    Fintype ↥(alternatingGroup α)

--| instance instUniqueSubtypePermMemSubgroupAlternatingGroupOfSubsingleton.{u_1} (α : Type u_1)
--|    [Fintype α] [DecidableEq α] [Subsingleton α] : Unique ↥(alternatingGroup α)

--| def Equiv.altCongrHom.{u_1, u_2} {α : Type u_1} [Fintype α] [DecidableEq α] {β : Type u_2}
--|    [Fintype β] [DecidableEq β] (e : α ≃ β) :
--|    ↥(alternatingGroup α) ≃* ↥(alternatingGroup β)
--|   The group isomorphism between `alternatingGroup`s induced by the given `Equiv`.
-- total

--| def alternatingGroup.ofSubtype.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (s : Finset α) : ↥(alternatingGroup ↥s) →* ↥(alternatingGroup α)
--|   The element of `alternatingGroup α` induced by an element of `alternatingGroup s`, when `s :
--|   Finset α`.
-- total

/-! ## Tags of operations not declared in this module -/
