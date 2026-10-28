import Mathlib.Order.Filter.ENNReal
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlibNew.Mathlib.Data.EReal.Basic
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.Order.Interval.Multiset
import WellDefinedMathlibNew.Mathlib.Order.LiminfLimsup
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Order.Filter.ENNReal`

Mirror of `Mathlib.Order.Filter.ENNReal` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.Filter.ENNReal`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

/-! ## Tags of operations not declared in this module -/

open scoped ENNReal

-- `ℝ≥0∞` is a complete lattice: `limsup` and `liminf` need no boundedness (only `u` eventually).
declare_well_defined trusted {β : Type*} (u : β → ℝ≥0∞) (f : Filter β) :
  Filter.limsup u f if [∀ᶠ x in f, DefinedAt (u x)]
declare_well_defined trusted {β : Type*} (u : β → ℝ≥0∞) (f : Filter β) :
  Filter.liminf u f if [∀ᶠ x in f, DefinedAt (u x)]

-- `EReal` is a complete lattice: `limsup` and `liminf` need no boundedness (only `u` eventually).
declare_well_defined trusted {β : Type*} (u : β → EReal) (f : Filter β) :
  Filter.limsup u f if [∀ᶠ x in f, DefinedAt (u x)]
declare_well_defined trusted {β : Type*} (u : β → EReal) (f : Filter β) :
  Filter.liminf u f if [∀ᶠ x in f, DefinedAt (u x)]
