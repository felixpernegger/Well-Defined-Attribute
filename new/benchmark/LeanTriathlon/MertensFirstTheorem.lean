/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/MertensFirstTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `MertensFirstTheorem`

Mirrored from `LiveLeanTriathlonSorry/MertensFirstTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat Set Real

@[well_defined]
def PrimesLe (n : ℕ) : Finset ℕ := (Finset.Icc 0 n).filter Nat.Prime

@[AMS 11]
theorem merten_first {n : ℕ} (hn : 2 ≤ n) :
  |- Real.log n + ∑ k ∈ PrimesLe n, Real.log k / k| ≤ 2 := by sorry

#well_defined_obligations merten_first
attribute [well_defined by
  all_goals try wd_arith
  intro x hx
  have := (Finset.mem_filter.mp hx).2.pos
  exact ⟨by exact_mod_cast this, by positivity⟩
  ] merten_first

end Main
