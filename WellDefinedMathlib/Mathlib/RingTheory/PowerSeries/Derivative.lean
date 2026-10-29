module

public import Mathlib.RingTheory.PowerSeries.Derivative
import all Mathlib.RingTheory.PowerSeries.Derivative
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Derivative
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.PiTopology
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.Derivative`

Mirror of `Mathlib.RingTheory.PowerSeries.Derivative` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.PowerSeries.Derivative`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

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
