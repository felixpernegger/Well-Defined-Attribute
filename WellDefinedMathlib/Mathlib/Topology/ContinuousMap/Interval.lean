module

public import Mathlib.Topology.ContinuousMap.Interval
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Topology.ContinuousMap.Interval`

The tags that can first be stated in `Mathlib.Topology.ContinuousMap.Interval` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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

/-! ## Tags of operations not declared in this module -/
