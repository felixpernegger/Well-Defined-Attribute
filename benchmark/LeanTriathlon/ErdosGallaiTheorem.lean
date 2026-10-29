/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/ErdosGallaiTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `ErdosGallaiTheorem`

Mirrored from `LiveLeanTriathlonSorry/ErdosGallaiTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[well_defined]
def degreeMultiset {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Multiset ℕ :=
  (Finset.univ : Finset V).val.map (fun v => G.degree v)

@[well_defined]
def degreeList {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List ℕ :=
  (degreeMultiset G).sort (· ≥ ·)

@[AMS 05]
theorem ErdosGallaiTheorem (d : List ℕ) (hd : d.SortedGE) :
    (∃ V, ∃ fV : Fintype V, ∃ G : SimpleGraph V, ∃ dG : DecidableRel G.Adj, degreeList G = d) ↔
    Even d.sum ∧
    ∀ k ∈ Set.Ioc 0 d.length,
      (d.take k).sum ≤ k * (k - 1) + ((d.drop k).map fun x => min x k).sum := by sorry

#well_defined_obligations ErdosGallaiTheorem
attribute [well_defined] ErdosGallaiTheorem

end Main
