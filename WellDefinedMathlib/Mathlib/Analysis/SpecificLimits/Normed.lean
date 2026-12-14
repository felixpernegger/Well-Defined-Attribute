module

public import Mathlib.Analysis.SpecificLimits.Normed
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.EReal.Inv
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecificLimits.Normed`

The tags that can first be stated in `Mathlib.Analysis.SpecificLimits.Normed` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
