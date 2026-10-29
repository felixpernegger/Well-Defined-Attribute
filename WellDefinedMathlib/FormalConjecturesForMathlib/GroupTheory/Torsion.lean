module

public import FormalConjecturesForMathlib.GroupTheory.Torsion
import all FormalConjecturesForMathlib.GroupTheory.Torsion
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.GroupTheory.OrderOfElement

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.GroupTheory.Torsion`

Mirror of `FormalConjecturesForMathlib.GroupTheory.Torsion` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.GroupTheory.Torsion`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Monoid.IsTorsionFree.{u_2} (G : Type u_2) [Monoid G] : Prop
--|   A predicate on a monoid saying that only `1` has finite order.
-- total

--| def AddMonoid.IsTorsionFree.{u_2} (G : Type u_2) [AddMonoid G] : Prop
--|   A predicate on an additive monoid saying that only `0` has finite order.
-- total

/-! ## Tags of operations not declared in this module -/
