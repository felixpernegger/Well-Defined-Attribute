/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/AztecDiamond.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `AztecDiamond`

Mirrored from `LiveLeanTriathlonSorry/AztecDiamond/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat

structure DominoTiling (s : Set (ℤ × ℤ)) where
  f : s → s
  inv : f^[2] = id
  tilt : ∀ x : s, |(f x).val.1 - x.val.1| + |(f x).val.2 - x.val.2| = 1

@[well_defined]
def AztecDiamond (n : ℕ) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | |(↑x.1 : ℝ) - 0.5| + |(↑x.2 : ℝ) - 0.5| ≤ n}

@[AMS 05]
theorem aztecDiamond_tiling (n : ℕ) :
    Nat.card (DominoTiling (AztecDiamond n)) = 2 ^ ((n + 1).choose 2) := by sorry

#well_defined_obligations aztecDiamond_tiling
attribute [well_defined by
  -- The diamond lies in a box, and a tiling is determined by its pairing `f : s → s`.
  have : (AztecDiamond n).Finite := by
    refine (Set.finite_Icc ((-(n : ℤ), -(n : ℤ)) : ℤ × ℤ) ((n : ℤ) + 1, (n : ℤ) + 1)).subset ?_
    rintro ⟨a, b⟩ h
    simp only [AztecDiamond, Set.mem_setOf_eq] at h
    have ha := le_trans (abs_nonneg _) (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h)
    have hb := le_trans (abs_nonneg _) (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)
    have ha' := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg ((b : ℝ) - 0.5))) h)
    have hb' := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg ((a : ℝ) - 0.5))) h)
    simp only [Set.mem_Icc, Prod.mk_le_mk]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      first
        | (have : (-(n : ℝ)) < a := by linarith [ha'.1]); exact_mod_cast this.le
        | (have : (-(n : ℝ)) < b := by linarith [hb'.1]); exact_mod_cast this.le
        | (have : (a : ℝ) < n + 1 := by linarith [ha'.2]); exact_mod_cast this.le
        | (have : (b : ℝ) < n + 1 := by linarith [hb'.2]); exact_mod_cast this.le
  have := this.to_subtype
  exact Finite.of_injective (fun t : DominoTiling (AztecDiamond n) => t.f)
    (fun t t' h => by cases t; cases t'; simp_all)
  ] aztecDiamond_tiling

end Main
