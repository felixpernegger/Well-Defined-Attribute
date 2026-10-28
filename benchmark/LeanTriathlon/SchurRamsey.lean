/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/SchurRamsey.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `SchurRamsey`

Mirrored from `LiveLeanTriathlonSorry/SchurRamsey/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Setoid Set

@[AMS 05]
theorem schur (n : ℕ) : ∃ S : ℕ, ∀ r : (Icc 1 S) → Fin n,
    ∃ u : Fin n,
        ∃ x y z : Icc 1 S,
            r x = u ∧ r y = u ∧ r z = u ∧ (x : ℕ) + y = z := by sorry

#well_defined_obligations schur
attribute [well_defined] schur

end Main
