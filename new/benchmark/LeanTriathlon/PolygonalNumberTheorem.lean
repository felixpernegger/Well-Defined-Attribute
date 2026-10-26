/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib.Tactic.Attr.Register
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Rify
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/PolygonalNumberTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `PolygonalNumberTheorem`

Mirrored from `LiveLeanTriathlonSorry/PolygonalNumberTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[well_defined]
def pol_num (m : ℤ) (k : ℤ) := m * k * (k - 1) / 2 + k

-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (m k : ℤ) : pol_num m k if [] := by
-- |   intro m k; wd_unfold
-- |   simp only [iff_true]
-- |   refine ⟨?_, two_ne_zero⟩
-- |   rw [mul_assoc]
-- |   exact Dvd.dvd.mul_left (Int.even_mul_pred_self k).two_dvd m

theorem polygonal_number_theorem_even (m N : ℤ) (hm1 : m ≥ 3) (hN : N ≥ 28 * m ^ 3) (hm2 : Even m) :
    ∃ (k1 k2 k3 k4 : ℤ), N = pol_num m k1 + pol_num m k2 + pol_num m k3 + pol_num m k4 ∨ N =
    pol_num m k1 + pol_num m k2 + pol_num m k3 + pol_num m k4 + 1 := by sorry

#well_defined_obligations polygonal_number_theorem_even
attribute [well_defined] polygonal_number_theorem_even

end Main
