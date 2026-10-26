/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/TverbergTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `TverbergTheorem`

Mirrored from `LiveLeanTriathlonSorry/TverbergTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 52]
theorem tverberg (d r : ℕ) (d_pos : 0 < d) (r_pos : 0 < r)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.card = (d + 1) * (r - 1) + 1) :
    ∃ (x : EuclideanSpace ℝ (Fin d)) (partition : Finpartition S),
      partition.parts.card = r ∧
      ∀ part ∈ partition.parts, x ∈ convexHull ℝ part := by sorry

#well_defined_obligations tverberg
attribute [well_defined] tverberg

end Main
