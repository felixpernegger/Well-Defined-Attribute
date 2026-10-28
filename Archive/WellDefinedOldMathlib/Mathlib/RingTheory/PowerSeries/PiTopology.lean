import Mathlib.RingTheory.PowerSeries.PiTopology
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Multiplicity
import WellDefinedOldMathlib.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedOldMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedOldMathlib.Mathlib.Topology.Instances.ENat

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.PiTopology`

Mirror of `Mathlib.RingTheory.PowerSeries.PiTopology` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.RingTheory.PowerSeries.PiTopology`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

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
