/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `SzemerediTheorem`

Mirrored from `LiveLeanTriathlonSorry/SzemerediTheorem/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat Filter Set

@[well_defined for body]
noncomputable def upperDensity (A : Set ℕ) : ℝ :=
  limsup (fun (n : ℕ) ↦ (A ∩ Icc 0 n).ncard / (↑n : ℝ)) atTop

@[AMS 05]
theorem szemeredi {A : Set ℕ} (h : 0 < upperDensity A) (n : ℕ) :
  ∃ a b : ℕ, b > 0 ∧ {a + k * b | k < n} ⊆ A := sorry

#well_defined_obligations szemeredi
prove_well_defined szemeredi

end Main
