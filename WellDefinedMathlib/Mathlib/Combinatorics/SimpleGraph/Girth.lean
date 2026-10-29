module

public import Mathlib.Combinatorics.SimpleGraph.Girth
import all Mathlib.Combinatorics.SimpleGraph.Girth
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Diam
public import WellDefinedMathlib.Mathlib.Data.ZMod.Basic

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Girth`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Girth` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Girth`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.egirth.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ∞
--|   The extended girth of a simple graph is the length of its smallest cycle, or `∞` if the graph
--|   is acyclic.
-- `⊤` for acyclic graphs, as documented: an honest value in `ℕ∞`.
-- total

--| def SimpleGraph.girth.{u_1} {α : Type u_1} (G : SimpleGraph α) : ℕ
--|   The girth of a simple graph is the length of its smallest cycle, or junk value `0` if the
--|   graph is acyclic.
declare_well_defined {α : Type*} (G : SimpleGraph α) : G.girth if ¬ G.IsAcyclic by
  · exact fun h => h_wd (SimpleGraph.egirth_eq_top.1 h)

/-! ## Tags of operations not declared in this module -/
