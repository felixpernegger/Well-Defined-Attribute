import Mathlib.Analysis.SpecificLimits.Normed
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedOldMathlib.Mathlib.Data.Nat.Prime.Defs
import WellDefinedOldMathlib.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedOldMathlib.Mathlib.GroupTheory.Coset.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.Ideal.Maps
import WellDefinedOldMathlib.Mathlib.Topology.Instances.EReal.Lemmas
import WellDefinedOldMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
import WellDefinedOldMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecificLimits.Normed`

Mirror of `Mathlib.Analysis.SpecificLimits.Normed` (see `Archive/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.SpecificLimits.Normed`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Units.oneSub.{u_4} {R : Type u_4} [NormedRing R] [HasSummableGeomSeries R] (t : R)
--|    (h : ‖t‖ < 1) : Rˣ
--|   In a normed ring with summable geometric series, a perturbation of `1` by an element `t` of
--|   distance less than `1` from `1` is a unit.  Here we construct its `Units` structure.
-- total

/-! ## Tags of operations not declared in this module -/

-- Overtagging fix: `ℕ∞` is a complete lattice (see `Mathlib.Data.ENat.Lattice`), so `limsup` and
-- `liminf` need no boundedness; this is the first module importing both.
declare_well_defined {β : Type*} (u : β → ℕ∞) (f : Filter β) : Filter.limsup u f if []
declare_well_defined {β : Type*} (u : β → ℕ∞) (f : Filter β) : Filter.liminf u f if []
