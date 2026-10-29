module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import all Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Span

/-!
# Well-definedness tags for `Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs`

Mirror of `Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsLocalRing.maximalIdeal.{u_1} (R : Type u_1) [CommSemiring R] [IsLocalRing R] :
--|    Ideal R
--|   The ideal of elements that are not units.
-- `[IsLocalRing R]` is in the signature.
-- total

/-! ## Tags of operations not declared in this module -/
