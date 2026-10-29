module

public import Mathlib.Analysis.SpecificLimits.Normed
import all Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps
public import WellDefinedMathlib.Mathlib.Topology.Instances.EReal.Lemmas
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecificLimits.Normed`

Mirror of `Mathlib.Analysis.SpecificLimits.Normed` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Analysis.SpecificLimits.Normed`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Units.oneSub.{u_4} {R : Type u_4} [NormedRing R] [HasSummableGeomSeries R] (t : R)
--|    (h : ‖t‖ < 1) : Rˣ
--|   In a normed ring with summable geometric series, a perturbation of `1` by an element `t` of
--|   distance less than `1` from `1` is a unit.  Here we construct its `Units` structure.
-- total

/-! ## Tags of operations not declared in this module -/

-- Overtagging fix: `ℕ∞` is a complete lattice (see `Mathlib.Data.ENat.Lattice`), so `limsup` and
-- `liminf` need no boundedness; this is the first module importing both.
-- trusted: delegation, the eventual `DefinedAt (u x)` condition is not shown by the body
-- (everywhere `DefinedAt`)
declare_well_defined trusted {β : Type*} (u : β → ℕ∞) (f : Filter β) :
  Filter.limsup u f if [∀ᶠ x in f, DefinedAt (u x)]
-- trusted: delegation, the eventual `DefinedAt (u x)` condition is not shown by the body
-- (everywhere `DefinedAt`)
declare_well_defined trusted {β : Type*} (u : β → ℕ∞) (f : Filter β) :
  Filter.liminf u f if [∀ᶠ x in f, DefinedAt (u x)]
