import Mathlib.Combinatorics.SimpleGraph.Metric
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Subgraph
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import WellDefinedMathlibNew.Mathlib.Data.ENat.Lattice

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Metric`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Metric` (see `new/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Metric`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.edist.{u_1} {V : Type u_1} (G : SimpleGraph V) (u v : V) : ℕ∞
--|   The extended distance between two vertices is the length of the shortest walk between them. It
--|   is `⊤` if no such walk exists.
-- `⊤` for unreachable vertices, as documented: an honest value in `ℕ∞`.
-- total

--| def SimpleGraph.dist.{u_1} {V : Type u_1} (G : SimpleGraph V) (u v : V) : ℕ
--|   The distance between two vertices is the length of the shortest walk between them. If no such
--|   walk exists, this uses the junk value of `0`.
declare_well_defined trusted {V : Type*} (G : SimpleGraph V) (u v : V) : G.dist u v
    if G.Reachable u v

--| def SimpleGraph.ball.{u_1} {V : Type u_1} (G : SimpleGraph V) (c : V) (r : ℕ∞) : Set V
--|   The open ball of radius `r` centered at the vertex `c` in the graph extended metric.
-- total

/-! ## Tags of operations not declared in this module -/
