module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Equiv
public import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Mathlib.Basic.Real.ENatENNReal
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.Int.ConditionallyCompleteOrder
public import WellDefinedMathlib.Mathlib.Data.Set.Card
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
public import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
public import WellDefinedMathlib.Mathlib.Topology.Algebra.InfiniteSum.Defs
public import WellDefinedMathlib.Mathlib.Topology.MetricSpace.Bounded
public import WellDefinedMathlib.Mathlib.Topology.OpenPartialHomeomorph.Defs
public import WellDefinedMathlib.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`

Mirror of `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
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

--| instance Asymptotics.transIsEquivalentIsEquivalent.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [NormedAddCommGroup β] {l : Filter α} :
--|    Trans (Asymptotics.IsEquivalent l) (Asymptotics.IsEquivalent l)
--|      (Asymptotics.IsEquivalent l)

--| instance Asymptotics.transEventuallyEqIsEquivalent.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [NormedAddCommGroup β] {l : Filter α} :
--|    Trans l.EventuallyEq (Asymptotics.IsEquivalent l) (Asymptotics.IsEquivalent l)

--| instance Asymptotics.transIsEquivalentEventuallyEq.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [NormedAddCommGroup β] {l : Filter α} :
--|    Trans (Asymptotics.IsEquivalent l) l.EventuallyEq (Asymptotics.IsEquivalent l)

--| instance Asymptotics.transIsEquivalentIsBigO.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} :
--|    Trans (Asymptotics.IsEquivalent l) (Asymptotics.IsBigO l) (Asymptotics.IsBigO l)

--| instance Asymptotics.transIsBigOIsEquivalent.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} :
--|    Trans (Asymptotics.IsBigO l) (Asymptotics.IsEquivalent l) (Asymptotics.IsBigO l)

--| instance Asymptotics.transIsEquivalentIsLittleO.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} :
--|    Trans (Asymptotics.IsEquivalent l) (Asymptotics.IsLittleO l)
--|      (Asymptotics.IsLittleO l)

--| instance Asymptotics.transIsLittleOIsEquivalent.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} :
--|    Trans (Asymptotics.IsLittleO l) (Asymptotics.IsEquivalent l)
--|      (Asymptotics.IsLittleO l)

--| instance Asymptotics.transIsEquivalentIsTheta.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} :
--|    Trans (Asymptotics.IsEquivalent l) (Asymptotics.IsTheta l) (Asymptotics.IsTheta l)

--| instance Asymptotics.transIsThetaIsEquivalent.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2}
--|    {β₂ : Type u_3} [NormedAddCommGroup β] [Norm β₂] {l : Filter α} :
--|    Trans (Asymptotics.IsTheta l) (Asymptotics.IsEquivalent l) (Asymptotics.IsTheta l)

/-! ## Tags of operations not declared in this module -/
