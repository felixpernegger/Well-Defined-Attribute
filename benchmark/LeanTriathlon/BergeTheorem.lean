/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/BergeTheorem.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BergeTheorem`

Mirrored from `LiveLeanTriathlonSorry/BergeTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open SimpleGraph SimpleGraph.Subgraph

open scoped symmDiff

variable {V : Type*} {G G' : SimpleGraph V}

@[well_defined]
def SimpleGraph.Subgraph.IsAugmentingPath (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧
  u ∉ M.support ∧
  v ∉ M.support ∧
  u ≠ v ∧
  p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe

@[well_defined]
private noncomputable def augmentingSymmDiff (M : G.Subgraph) {u v : V} (p : G.Walk u v) :
    G.Subgraph where
  verts := {w | ∃ x, (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj w x}
  Adj := (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj
  adj_sub h :=
    symmDiff_le_sup.trans (sup_le (Subgraph.spanningCoe_le M) (p.toSubgraph.spanningCoe_le)) h
  edge_vert h := ⟨_, h⟩
  symm := (M.spanningCoe ∆ p.toSubgraph.spanningCoe).symm

@[AMS 05]
theorem SimpleGraph.Subgraph.IsMatching.berge
    [Fintype V] [DecidableEq V] {M : G.Subgraph} (hM : M.IsMatching) :
    (∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard) ↔
    ∀ {u v : V} (p : G.Walk u v), ¬M.IsAugmentingPath p := by sorry

#well_defined_obligations SimpleGraph.Subgraph.IsMatching.berge
-- tool: context pruning drops `[Fintype V] [DecidableEq V]`, which the obligations need.
set_option well_defined.pruneContext false in
attribute [well_defined by
  all_goals exact Set.toFinite _
  ] SimpleGraph.Subgraph.IsMatching.berge

end Main
