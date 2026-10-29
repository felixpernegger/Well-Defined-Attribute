module

public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import all Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.LiminfLimsup

/-!
# Well-definedness tags for `Mathlib.Topology.Algebra.InfiniteSum.SummationFilter`

Mirror of `Mathlib.Topology.Algebra.InfiniteSum.SummationFilter` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.Algebra.InfiniteSum.SummationFilter`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SummationFilter.support.{u_2} {β : Type u_2} (L : SummationFilter β) : Set β
--|   The support of a summation filter (its `lim inf`, considered as a filter of sets).
-- total

--| def SummationFilter.map.{u_2, u_3} {β : Type u_2} {γ : Type u_3} (L : SummationFilter β)
--|    (f : β ↪ γ) : SummationFilter γ
--|   Pushforward of a summation filter along an embedding.
--|
--|   (We define this only for embeddings, rather than arbitrary maps, since this is the only case
--|   needed for the intended applications, and this avoids requiring a `DecidableEq` instance on
--|   `γ`.)
-- total

--| def SummationFilter.comap.{u_2, u_3} {β : Type u_2} {γ : Type u_3} (L : SummationFilter β)
--|    (f : γ ↪ β) : SummationFilter γ
--|   Pullback of a summation filter along an embedding.
-- total

--| def SummationFilter.unconditional.{u_2} (β : Type u_2) : SummationFilter β
--|   **Unconditional summation**: a function on `β` is said to be *unconditionally summable* if its
--|   partial sums over finite subsets converge with respect to the `atTop` filter.

--| def SummationFilter.conditional.{u_2} (β : Type u_2) [Preorder β] [LocallyFiniteOrder β] :
--|    SummationFilter β
--|   **Conditional summation**, for ordered types `β` such that closed intervals `[x, y]` are
--|   finite: this corresponds to limits of finite sums over larger and larger intervals.
-- total

/-! ## Tags of operations not declared in this module -/
