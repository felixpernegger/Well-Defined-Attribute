module

public import Mathlib.Order.Filter.ENNReal
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.EReal.Basic
public import WellDefinedMathlib.Mathlib.Order.LiminfLimsup
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Order.Filter.ENNReal`

The tags that can first be stated in `Mathlib.Order.Filter.ENNReal` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

/-! ## Tags of operations not declared in this module -/

open scoped ENNReal

-- `ℝ≥0∞` is a complete lattice: `limsup` and `liminf` need no boundedness (only `u` eventually).
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {β : Type*} (u : β → ℝ≥0∞) (f : Filter β) :
  Filter.limsup u f if [∀ᶠ x in f, DefinedAt (u x)]
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {β : Type*} (u : β → ℝ≥0∞) (f : Filter β) :
  Filter.liminf u f if [∀ᶠ x in f, DefinedAt (u x)]

-- `EReal` is a complete lattice: `limsup` and `liminf` need no boundedness (only `u` eventually).
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {β : Type*} (u : β → EReal) (f : Filter β) :
  Filter.limsup u f if [∀ᶠ x in f, DefinedAt (u x)]
-- trusted: delegation, the body needs `DefinedAt (u x)` for all `x`, the tag gives it eventually
declare_well_defined trusted {β : Type*} (u : β → EReal) (f : Filter β) :
  Filter.liminf u f if [∀ᶠ x in f, DefinedAt (u x)]
