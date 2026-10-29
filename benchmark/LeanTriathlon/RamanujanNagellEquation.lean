/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/RamanujanNagellEquation.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `RamanujanNagellEquation`

Mirrored from `LiveLeanTriathlonSorry/RamanujanNagellEquation/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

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
