/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/BrunTitchmarshTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `BrunTitchmarshTheorem`

Mirrored from `LiveLeanTriathlonSorry/BrunTitchmarshTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

@[AMS 11]
theorem brunTitchmarsh {x q a : ℕ} (ha : a < q) (hq : q < x) :
    {m ∈ Finset.range (x + 1) | m.Prime ∧ a = m%q}.card
      < 2 * x / (φ q * Real.log (x / (q : ℝ))) := by sorry

#well_defined_obligations brunTitchmarsh
attribute [well_defined by
  · exact Nat.cast_ne_zero.mpr (by omega)
  · have : 0 < q := by omega
    have : 0 < x := by omega
    positivity
  · refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne') ?_
    refine (Real.log_pos ?_).ne'
    rw [one_lt_div (by exact_mod_cast (show 0 < q by omega))]
    exact_mod_cast hq
  ] brunTitchmarsh

end Main
