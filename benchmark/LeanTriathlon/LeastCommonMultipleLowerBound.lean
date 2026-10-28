/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.Tactic.Attr.Register
import LiveLeanTriathlonSorry.Util.Attributes
import LiveLeanTriathlonSorry.Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Div.Basic
import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/LeastCommonMultipleLowerBound.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `LeastCommonMultipleLowerBound`

Mirrored from `LiveLeanTriathlonSorry/LeastCommonMultipleLowerBound/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 11]
theorem Nat.LCM_lower_bound (n : ℕ) (hn : 7 ≤ n) : 2 ^ n ≤ LCM n := sorry

#well_defined_obligations Nat.LCM_lower_bound
attribute [well_defined] Nat.LCM_lower_bound

end Main
