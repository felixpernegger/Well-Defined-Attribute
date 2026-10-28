import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Equiv
import WellDefinedMathlibNew.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlibNew.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlibNew.Mathlib.Analysis.Asymptotics.Defs
import WellDefinedMathlibNew.Mathlib.Basic.Real.ENatENNReal
import WellDefinedMathlibNew.Mathlib.Data.EReal.Operations
import WellDefinedMathlibNew.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlibNew.Mathlib.Data.Set.Card
import WellDefinedMathlibNew.Mathlib.Dynamics.PeriodicPts.Defs
import WellDefinedMathlibNew.Mathlib.GroupTheory.Coset.Defs
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Topology.Algebra.InfiniteSum.Defs
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.Bounded
import WellDefinedMathlibNew.Mathlib.Topology.OpenPartialHomeomorph.Defs
import WellDefinedMathlibNew.Mathlib.Topology.UniformSpace.Completion

/-!
# Well-definedness tags for `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`

Mirror of `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` (see `new/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Asymptotics.IsEquivalent.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    [NormedAddCommGroup β] (l : Filter α) (u v : α → β) : Prop
--|   Two functions `u` and `v` are said to be asymptotically equivalent along a filter `l` (denoted
--|   as `u ~[l] v` in the `Asymptotics` namespace) when `u x - v x = o(v x)` as `x` converges along
--|   `l`.
-- Only depends on `u` and `v` eventually along `l` (`IsEquivalent.congr_left`/`congr_right`).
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
