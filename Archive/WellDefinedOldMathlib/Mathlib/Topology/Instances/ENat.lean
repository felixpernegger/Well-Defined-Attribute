import Mathlib.Topology.Instances.ENat
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedOldMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedOldMathlib.Mathlib.Data.ENat.Basic
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedOldMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedOldMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedOldMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedOldMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.Instances.ENat`

Mirror of `Mathlib.Topology.Instances.ENat` (see `Archive/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Topology.Instances.ENat`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance ENat.instTopologicalSpace : TopologicalSpace ℕ∞
-- total

/-! ## Tags of operations not declared in this module -/
