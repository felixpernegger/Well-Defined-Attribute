module

public import FormalConjecturesForMathlib.RingTheory.Noetherian.Defs
import all FormalConjecturesForMathlib.RingTheory.Noetherian.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.RingTheory.Noetherian.Defs`

Mirror of `FormalConjecturesForMathlib.RingTheory.Noetherian.Defs` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.RingTheory.Noetherian.Defs`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev IsRightNoetherianRing.{u} (R : Type u) [Semiring R] : Prop
--|   A semiring is right Noetherian if it is Noetherian as a right module over itself.
-- total

/-! ## Tags of operations not declared in this module -/
