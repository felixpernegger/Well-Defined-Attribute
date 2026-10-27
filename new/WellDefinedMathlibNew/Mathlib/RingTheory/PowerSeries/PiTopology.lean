import Mathlib.RingTheory.PowerSeries.PiTopology
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.RingTheory.Multiplicity
import WellDefinedMathlibNew.Mathlib.RingTheory.PowerSeries.Basic
import WellDefinedMathlibNew.Mathlib.SetTheory.Cardinal.Finite
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.Instances.ENat

/-!
# Well-definedness tags for `Mathlib.RingTheory.PowerSeries.PiTopology`

Mirror of `Mathlib.RingTheory.PowerSeries.PiTopology` (see `new/scripts/mirror.py`). The imports and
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
