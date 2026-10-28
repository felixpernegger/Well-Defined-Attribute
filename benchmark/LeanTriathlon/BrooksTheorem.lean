/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/BrooksTheorem.lean` by
-- `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BrooksTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrooksTheorem/All.lean` by `Archive/scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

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
