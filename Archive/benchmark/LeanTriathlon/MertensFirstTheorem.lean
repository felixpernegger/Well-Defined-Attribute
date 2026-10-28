/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `MertensFirstTheorem`

Mirrored from `LiveLeanTriathlonSorry/MertensFirstTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat Set Real

@[well_defined for body]
def PrimesLe (n : ℕ) : Finset ℕ := (Finset.Icc 0 n).filter Nat.Prime

@[AMS 11]
theorem merten_first {n : ℕ} (hn : 2 ≤ n) :
  |- Real.log n + ∑ k ∈ PrimesLe n, Real.log k / k| ≤ 2 := by sorry

#well_defined_obligations merten_first
prove_well_defined merten_first by
  all_goals try wd_arith
  intro x hx
  have := (Finset.mem_filter.mp hx).2.pos
  exact ⟨by exact_mod_cast this, by positivity⟩

end Main
