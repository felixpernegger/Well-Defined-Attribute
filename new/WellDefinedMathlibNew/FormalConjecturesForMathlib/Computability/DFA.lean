import FormalConjecturesForMathlib.Computability.DFA
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Field.Defs
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedMathlibNew.Mathlib.Data.Finset.Prod
import WellDefinedMathlibNew.Mathlib.Data.Fintype.Card
import WellDefinedMathlibNew.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedMathlibNew.Mathlib.Data.NNRat.Defs
import WellDefinedMathlibNew.Mathlib.Data.PNat.Notation
import WellDefinedMathlibNew.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Computability.DFA`

Mirror of `FormalConjecturesForMathlib.Computability.DFA` (see `new/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Computability.DFA`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| def DFA.IsSynchronizingWord.{u_1, u_2} {α : Type u_1} {σ : Type u_2} (M : DFA α σ)
--|    (w : List α) : Prop
--|   A word `w` is a **synchronizing word** (or reset word) for a DFA `M` if reading `w` from any
--|   state leads to the same single state.
-- total

--| def DFA.IsSynchronizing.{u_1, u_2} {α : Type u_1} {σ : Type u_2} (M : DFA α σ) : Prop
--|   A DFA `M` is **synchronizing** if it has at least one synchronizing word.
-- total

/-! ## Tags of operations not declared in this module -/
