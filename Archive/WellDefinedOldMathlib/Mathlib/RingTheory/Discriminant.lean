import Mathlib.RingTheory.Discriminant
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.FieldTheory.Galois.Basic
import WellDefinedOldMathlib.Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Trace.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Discriminant`

Mirror of `Mathlib.RingTheory.Discriminant` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.RingTheory.Discriminant`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Algebra.discr.{u, v, w} {ι : Type w} [DecidableEq ι] (A : Type u) {B : Type v}
--|    [CommRing A] [CommRing B] [Algebra A B] [Fintype ι] (b : ι → B) : A
--|   Given an `A`-algebra `B` and `b`, an `ι`-indexed family of elements of `B`, we define `discr A
--|   ι b` as the determinant of `traceMatrix A ι b`.
-- The determinant of the trace matrix, as defined; `0` for dependent families is a theorem.
-- Junk enters only through `Algebra.trace` (tagged there, if at all).
-- total

/-! ## Tags of operations not declared in this module -/
