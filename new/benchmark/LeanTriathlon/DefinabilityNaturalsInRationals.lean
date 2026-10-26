/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/DefinabilityNaturalsInRationals.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `DefinabilityNaturalsInRationals`

Mirrored from `LiveLeanTriathlonSorry/DefinabilityNaturalsInRationals/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open FirstOrder FirstOrder.Language FirstOrder.Ring
noncomputable section

instance : Language.ring.Structure ℚ := (compatibleRingOfRing ℚ).toStructure

@[AMS 03]
theorem nat_definable_in_rat :
    (∅ : Set ℚ).Definable₁ Language.ring (Set.range (Nat.cast : ℕ → ℚ)) := by sorry

#well_defined_obligations nat_definable_in_rat
attribute [well_defined] nat_definable_in_rat

end

end Main
