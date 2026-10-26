import Mathlib.Data.Finset.Density
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.Nat.Factorial.Basic
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Finset.Density`

Mirror of `Mathlib.Data.Finset.Density` (see `old/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Data.Finset.Density`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Finset.dens.{u_2} {α : Type u_2} [Fintype α] (s : Finset α) : ℚ≥0
--|   Density of a finset.
--|
--|   `dens s` is the number of elements of `s` divided by the size of the ambient type `α`.
-- Questionable: undocumented: for empty `α` it is `0 / 0 = 0` (the density of `∅` in an
-- empty type), where there is no meaningful proportion; `dens_univ` needs `Nonempty α`.
declare_well_defined {α : Type*} [Fintype α] (s : Finset α) : Finset.dens s if Nonempty α

/-! ## Tags of operations not declared in this module -/
