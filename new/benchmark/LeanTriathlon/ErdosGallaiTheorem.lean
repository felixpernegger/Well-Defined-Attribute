/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/ErdosGallaiTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `ErdosGallaiTheorem`

Mirrored from `LiveLeanTriathlonSorry/ErdosGallaiTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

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
