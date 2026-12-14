module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`

The tags that can first be stated in `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Asymptotics.IsEquivalent.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [NormedAddCommGroup β] (l : Filter α) (u v : α → β) : Prop
--|   Two functions `u` and `v` are said to be asymptotically equivalent along a filter `l` (denoted
--|   as `u ~[l] v` in the `Asymptotics` namespace) when `u x - v x = o(v x)` as `x` converges along
--|   `l`.
-- Only depends on `u` and `v` eventually along `l` (`IsEquivalent.congr_left`/`congr_right`).
-- trusted: delegation, the eventual `DefinedAt` conditions are not shown by the body, which unfolds
-- to `DefinedAt` of `u` and `v` everywhere
declare_well_defined trusted {α β : Type*} [NormedAddCommGroup β] (l : Filter α) (u v : α → β) :
  Asymptotics.IsEquivalent l u v if [∀ᶠ x in l, DefinedAt (u x), ∀ᶠ x in l, DefinedAt (v x)]

/-! ## Tags of operations not declared in this module -/
