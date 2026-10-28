import Mathlib.Order.Filter.ENNReal
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
import WellDefinedMathlib.Mathlib.Data.EReal.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedMathlib.Mathlib.Order.LiminfLimsup
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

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
