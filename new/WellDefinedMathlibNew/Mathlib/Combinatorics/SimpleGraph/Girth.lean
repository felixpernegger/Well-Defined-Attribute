import Mathlib.Combinatorics.SimpleGraph.Girth
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.CycleGraph
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Diam
import WellDefinedMathlibNew.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Girth`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Girth` (see `new/scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Girth`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def SimpleGraph.egirth.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ∞
--|   The extended girth of a simple graph is the length of its smallest cycle, or `∞` if the graph
--|   is acyclic.
-- `⊤` for acyclic graphs, as documented: an honest value in `ℕ∞`.
-- total

--| def SimpleGraph.girth.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The girth of a simple graph is the length of its smallest cycle, or junk value `0` if the
--|   graph is acyclic.
declare_well_defined trusted {α : Type*} (G : SimpleGraph α) : G.girth if ¬ G.IsAcyclic

/-! ## Tags of operations not declared in this module -/
