/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/JonesLemma.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `JonesLemma`

Mirrored from `LiveLeanTriathlonSorry/JonesLemma/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open TopologicalSpace Cardinal Set

@[AMS 54]
theorem jones {X : Type*} [TopologicalSpace X] [SeparableSpace X] [NormalSpace X] {Y : Set X}
    (hc : IsClosed Y) (hd : IsDiscrete Y) : 2 ^ #Y ≤ 𝔠 := by sorry

#well_defined_obligations jones
attribute [well_defined] jones

end Main
