/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `JonesLemma`

Mirrored from `LiveLeanTriathlonSorry/JonesLemma/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open TopologicalSpace Cardinal Set

@[AMS 54]
theorem jones {X : Type*} [TopologicalSpace X] [SeparableSpace X] [NormalSpace X] {Y : Set X}
    (hc : IsClosed Y) (hd : IsDiscrete Y) : 2 ^ #Y ≤ 𝔠 := by sorry

#well_defined_obligations jones
prove_well_defined jones

end Main
