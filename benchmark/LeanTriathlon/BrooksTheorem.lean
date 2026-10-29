/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/BrooksTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BrooksTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrooksTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Finset

@[AMS 05]
theorem brooks_theorem {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h_connected : G.Connected) :
    (G.chromaticNumber ≤ G.maxDegree) ∨
    (∃ n : ℕ, Nonempty (G ≃g SimpleGraph.completeGraph (Fin n))) ∨
    (∃ n : ℕ, Nonempty (G ≃g SimpleGraph.cycleGraph (2 * n + 3))) := by sorry

#well_defined_obligations brooks_theorem
attribute [well_defined] brooks_theorem

end Main
