/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedOldBenchmark

/-! # LeanTriathlon: `SzemerediTheorem`

Mirrored from `LiveLeanTriathlonSorry/SzemerediTheorem/All.lean` by `Archive/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Nat Filter Set

@[well_defined for body]
noncomputable def upperDensity (A : Set ℕ) : ℝ :=
  limsup (fun (n : ℕ) ↦ (A ∩ Icc 0 n).ncard / (↑n : ℝ)) atTop

@[AMS 05]
-- ported: `_root_.`, as `open Set` also finds `Set.upperDensity` of `FormalConjecturesForMathlib`
-- (imported through `WellDefinedOldMathlib`).
theorem szemeredi {A : Set ℕ} (h : 0 < _root_.upperDensity A) (n : ℕ) :
  ∃ a b : ℕ, b > 0 ∧ {a + k * b | k < n} ⊆ A := sorry

-- not refactored: needs an explicit default value (the density `|A ∩ [0, n]| / n` at `n = 0`);
-- postponed.
-- junk, benign: the density `|A ∩ [0, n]| / n` is junk (`0`) at `n = 0`, one term of a `limsup`.
-- The other conditions (finiteness, boundedness by `2`) hold.
#well_defined_obligations szemeredi
prove_well_defined szemeredi

end Main
