module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SzegedIndex
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SzegedIndex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SzegedIndex`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SzegedIndex` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.SzegedIndex`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.szeged_aux.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    (u v : α) : ℕ
--|   Auxiliary function for Szeged index: counts vertices closer to u than v.
-- Compares `edist`, so vertices not reachable from `u` are honestly never closer to `u`.
-- total

--| def SimpleGraph.szegedIndex.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α)
--|    [DecidableRel G.Adj] : ℕ
--|   The Szeged index of `G`.
--|
--|   This is define as the sum `∑_{uv ∈ E(G)} n_u(u,v) * n_v(u,v)` where `n_u(uv)` is the number of
--|   vertices closer to `u` than `v`.
-- total

--| def SimpleGraph.computable_szeged_aux.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] (u v : α) : ℕ
--|   Computable Szeged auxiliary: count vertices closer to u than v.
-- Compares `computable_dist` (`= dist`, junk `0` for unreachable vertices): if `u` and `v`
-- lie in different components, vertices of `v`'s component count as closer to `u`.
-- `szeged_aux` (with `edist`) gives the honest count.
-- trusted: false obligation, the body compares `dist w u < dist w v` for every `w`, needing `w`
-- reachable from `u` and `v`; for `w` in another component both are junk `0`, so `w` is not
-- counted, which is the honest answer
declare_well_defined trusted {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (u v : α) :
  G.computable_szeged_aux u v if G.Reachable u v

--| def SimpleGraph.computable_szeged_index.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Computable Szeged index.
-- Only evaluates `computable_szeged_aux` on edges, where it equals `szeged_aux`
-- (`szeged_eq_computable`).
-- total

/-! ## Tags of operations not declared in this module -/
