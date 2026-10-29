/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Tactic.Attr.Register
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic.Rify
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/PolygonalNumberTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `PolygonalNumberTheorem`

Mirrored from `LiveLeanTriathlonSorry/PolygonalNumberTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

-- port: the proof of old's `well_defined_iff … if []`.
@[well_defined by
  rw [mul_assoc]
  exact Dvd.dvd.mul_left (Int.even_mul_pred_self k).two_dvd m]
def pol_num (m : ℤ) (k : ℤ) := m * k * (k - 1) / 2 + k

theorem polygonal_number_theorem_even (m N : ℤ) (hm1 : m ≥ 3) (hN : N ≥ 28 * m ^ 3) (hm2 : Even m) :
    ∃ (k1 k2 k3 k4 : ℤ), N = pol_num m k1 + pol_num m k2 + pol_num m k3 + pol_num m k4 ∨ N =
    pol_num m k1 + pol_num m k2 + pol_num m k3 + pol_num m k4 + 1 := by sorry

#well_defined_obligations polygonal_number_theorem_even
attribute [well_defined] polygonal_number_theorem_even

end Main
