import Mathlib.Topology.Instances.ENat
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Set.Scalar
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlib.Mathlib.Data.ENat.Basic
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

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
