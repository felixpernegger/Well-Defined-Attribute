module

public import Mathlib.RingTheory.PowerSeries.PiTopology
import all Mathlib.RingTheory.PowerSeries.PiTopology
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.RingTheory.PowerSeries.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Finite
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.Instances.ENat

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.PiTopology`

Mirror of `Mathlib.RingTheory.PowerSeries.PiTopology` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.PowerSeries.PiTopology`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def PowerSeries.WithPiTopology.instTopologicalSpace.{u_1} (R : Type u_1)
--|    [TopologicalSpace R] : TopologicalSpace (PowerSeries R)
--|   The pointwise topology on `PowerSeries`
-- total

--| def PowerSeries.WithPiTopology.instUniformSpace.{u_1} (R : Type u_1) [UniformSpace R] :
--|    UniformSpace (PowerSeries R)
--|   The product uniformity on `PowerSeries`
-- total

/-! ## Tags of operations not declared in this module -/
