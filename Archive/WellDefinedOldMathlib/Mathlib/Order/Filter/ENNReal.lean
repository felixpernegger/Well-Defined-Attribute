import Mathlib.Order.Filter.ENNReal
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Notation.Indicator
import WellDefinedOldMathlib.Mathlib.Data.EReal.Basic
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedOldMathlib.Mathlib.Order.LiminfLimsup
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Order.Filter.ENNReal`

Mirror of `Mathlib.Order.Filter.ENNReal` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Order.Filter.ENNReal`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

/-! ## Tags of operations not declared in this module -/

open scoped ENNReal

-- `ℝ≥0∞` is a complete lattice: `limsup` and `liminf` need no boundedness.
declare_well_defined {β : Type*} (u : β → ℝ≥0∞) (f : Filter β) : Filter.limsup u f if []
declare_well_defined {β : Type*} (u : β → ℝ≥0∞) (f : Filter β) : Filter.liminf u f if []

-- `EReal` is a complete lattice: `limsup` and `liminf` need no boundedness.
declare_well_defined {β : Type*} (u : β → EReal) (f : Filter β) : Filter.limsup u f if []
declare_well_defined {β : Type*} (u : β → EReal) (f : Filter β) : Filter.liminf u f if []
