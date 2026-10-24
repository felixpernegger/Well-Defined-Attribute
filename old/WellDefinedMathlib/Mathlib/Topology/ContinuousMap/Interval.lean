import Mathlib.Topology.ContinuousMap.Interval
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finset.Max
import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedMathlib.Mathlib.Data.PNat.Notation
import WellDefinedMathlib.Mathlib.Order.ConditionallyCompleteLattice.Basic
import WellDefinedMathlib.Mathlib.Order.Filter.AtTopBot.Defs
import WellDefinedMathlib.Mathlib.Order.Interval.Finset.Defs
import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.ContinuousMap.Interval`

Mirror of `Mathlib.Topology.ContinuousMap.Interval` (see `old/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Topology.ContinuousMap.Interval`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def ContinuousMap.IccInclusionLeft.{u_1} {α : Type u_1} [LinearOrder α]
--|    [TopologicalSpace α] {a b c : α} [Fact (b ≤ c)] : C(↑(Set.Icc a b), ↑(Set.Icc a c))
--|   The embedding into an interval from a sub-interval lying on the left, as a `ContinuousMap`.
-- total

--| def ContinuousMap.IccInclusionRight.{u_1} {α : Type u_1} [LinearOrder α]
--|    [TopologicalSpace α] {a b c : α} [Fact (a ≤ b)] : C(↑(Set.Icc b c), ↑(Set.Icc a c))
--|   The embedding into an interval from a sub-interval lying on the right, as a `ContinuousMap`.
-- total

--| def ContinuousMap.projIccCM.{u_1} {α : Type u_1} [LinearOrder α] [TopologicalSpace α]
--|    [OrderTopology α] {a b : α} [Fact (a ≤ b)] : C(α, ↑(Set.Icc a b))
--|   The map `projIcc` from `α` onto an interval in `α`, as a `ContinuousMap`.
-- total

--| def ContinuousMap.IccExtendCM.{u_1, u_2} {α : Type u_1} [LinearOrder α]
--|    [TopologicalSpace α] [OrderTopology α] {a b : α} [Fact (a ≤ b)] {E : Type u_2}
--|    [TopologicalSpace E] : C(C(↑(Set.Icc a b), E), C(α, E))
--|   The extension operation from continuous maps on an interval to continuous maps on the whole
--|   type, as a `ContinuousMap`.
-- total

--| def ContinuousMap.concat.{u_1, u_2} {α : Type u_1} [LinearOrder α] [TopologicalSpace α]
--|    [OrderTopology α] {a b c : α} [Fact (a ≤ b)] [Fact (b ≤ c)] {E : Type u_2}
--|    [TopologicalSpace E] (f : C(↑(Set.Icc a b), E)) (g : C(↑(Set.Icc b c), E)) :
--|    C(↑(Set.Icc a c), E)
--|   The concatenation of two continuous maps defined on adjacent intervals. If the values of the
--|   functions on the common bound do not agree, this is defined as an arbitrarily chosen constant
--|   map. See `concatCM` for the corresponding map on the subtype of compatible function pairs.
declare_well_defined {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {a b c : α} [Fact (a ≤ b)] [Fact (b ≤ c)] {E : Type*} [TopologicalSpace E]
    (f : ContinuousMap (Set.Icc a b) E) (g : ContinuousMap (Set.Icc b c) E) :
    ContinuousMap.concat f g if f ⊤ = g ⊥

--| def ContinuousMap.concatCM.{u_1, u_2} {α : Type u_1} [LinearOrder α] [TopologicalSpace α]
--|    [OrderTopology α] {a b c : α} [Fact (a ≤ b)] [Fact (b ≤ c)] {E : Type u_2}
--|    [TopologicalSpace E] : C({ fg // fg.1 ⊤ = fg.2 ⊥ }, C(↑(Set.Icc a c), E))
--|   The concatenation of compatible pairs of continuous maps on adjacent intervals, defined as a
--|   `ContinuousMap` on a subtype of the product.
-- total

/-! ## Tags of operations not declared in this module -/
