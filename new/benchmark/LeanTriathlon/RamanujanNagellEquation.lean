/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/RamanujanNagellEquation.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `RamanujanNagellEquation`

Mirrored from `LiveLeanTriathlonSorry/RamanujanNagellEquation/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat Set

@[AMS 11]
theorem ramanujan_nagell (n : ℕ) (hn : 3 ≤ n):
    (∃ x, 2 ^ n - 7 = x ^ 2) ↔ n ∈ ({3, 4, 5, 7, 15} : Set ℕ) := by sorry

#well_defined_obligations ramanujan_nagell
attribute [well_defined by
  calc 7 ≤ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  ] ramanujan_nagell

end Main
