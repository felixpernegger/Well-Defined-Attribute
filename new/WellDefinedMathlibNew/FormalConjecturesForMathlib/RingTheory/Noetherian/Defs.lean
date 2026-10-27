import FormalConjecturesForMathlib.RingTheory.Noetherian.Defs
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlibNew.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.RingTheory.Noetherian.Defs`

Mirror of `FormalConjecturesForMathlib.RingTheory.Noetherian.Defs` (see `new/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.RingTheory.Noetherian.Defs`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev IsRightNoetherianRing.{u} (R : Type u) [Semiring R] : Prop
--|   A semiring is right Noetherian if it is Noetherian as a right module over itself.
-- total

/-! ## Tags of operations not declared in this module -/
