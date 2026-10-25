/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `HardyLittlewoodTauberian`

Mirrored from `LiveLeanTriathlonSorry/HardyLittlewoodTauberian/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Filter Topology Asymptotics Real

@[AMS 26]
theorem tauberian {a : ℕ → ℝ} (ha : 0 ≤ a)
    (h : (fun (y : ℝ) ↦ ∑' k : ℕ, a k * rexp (-k * y)) ~[𝓝[>] 0] (fun (y : ℝ) ↦ 1 / y)) :
    (fun n ↦ ∑ k ∈ Finset.range n, a k) ~[atTop] (fun n ↦ ↑n) := sorry

-- self-guarding: `∑' k, a k * exp (-k * y)` is only summable for small `y > 0` if `h` holds: as
-- `a ≥ 0`, divergence at `y₀` means divergence on `(0, y₀]`, where the junk `tsum = 0` contradicts
-- `~ 1 / y`. `y ≠ 0` holds eventually in `𝓝[>] 0`, the only place `h` looks.
#well_defined_obligations tauberian
prove_well_defined tauberian

end Main
