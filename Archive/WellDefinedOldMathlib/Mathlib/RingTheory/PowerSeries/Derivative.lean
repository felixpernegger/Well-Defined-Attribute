import Mathlib.RingTheory.PowerSeries.Derivative
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedOldMathlib.Mathlib.GroupTheory.FreeGroup.Basic
import WellDefinedOldMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.PowerSeries.PiTopology
import WellDefinedOldMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.Derivative`

Mirror of `Mathlib.RingTheory.PowerSeries.Derivative` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.PowerSeries.Derivative`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def PowerSeries.derivative.{u_1} {R : Type u_1} [CommSemiring R] :
--|    Derivation R (PowerSeries R) (PowerSeries R)
--|   The formal derivative of a formal power series
-- total

--| def PowerSeries.derivativeFun.{u_1} {R : Type u_1} [CommSemiring R] (f : PowerSeries R) :
--|    PowerSeries R
--|   The formal derivative of a power series in one variable. This is defined here as a function,
--|   but will be packaged as a derivation `derivative` on `R⟦X⟧`.
-- skip: deprecated (use `PowerSeries.derivative`)

/-! ## Tags of operations not declared in this module -/
