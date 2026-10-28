import FormalConjecturesForMathlib.RingTheory.Noetherian.Defs
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.RingTheory.Noetherian.Defs`

Mirror of `FormalConjecturesForMathlib.RingTheory.Noetherian.Defs` (see `Archive/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.RingTheory.Noetherian.Defs`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev IsRightNoetherianRing.{u} (R : Type u) [Semiring R] : Prop
--|   A semiring is right Noetherian if it is Noetherian as a right module over itself.
-- total

/-! ## Tags of operations not declared in this module -/
