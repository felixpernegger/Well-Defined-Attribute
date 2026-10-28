import FormalConjecturesForMathlib.Computability.DFA
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Field.Defs
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedOldMathlib.Mathlib.Data.Finset.Prod
import WellDefinedOldMathlib.Mathlib.Data.Fintype.Card
import WellDefinedOldMathlib.Mathlib.Data.Int.Cast.Lemmas
import WellDefinedOldMathlib.Mathlib.Data.NNRat.Defs
import WellDefinedOldMathlib.Mathlib.Data.PNat.Notation
import WellDefinedOldMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Computability.DFA`

Mirror of `FormalConjecturesForMathlib.Computability.DFA` (see `Archive/scripts/mirror.py`). The imports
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
