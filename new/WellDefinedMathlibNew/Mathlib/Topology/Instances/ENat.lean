import Mathlib.Topology.Instances.ENat
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Set.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Pointwise.Set.Scalar
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Submonoid.Membership
import WellDefinedMathlibNew.Mathlib.Data.ENat.Basic
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.GroupTheory.Subgroup.Center
import WellDefinedMathlibNew.Mathlib.Order.Filter.Cofinite
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic
import WellDefinedMathlibNew.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlibNew.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.Instances.ENat`

Mirror of `Mathlib.Topology.Instances.ENat` (see `new/scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Topology.Instances.ENat`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance ENat.instTopologicalSpace : TopologicalSpace ℕ∞
-- total

/-! ## Tags of operations not declared in this module -/
