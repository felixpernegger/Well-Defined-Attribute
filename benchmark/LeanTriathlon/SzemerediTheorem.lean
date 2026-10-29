/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/SzemerediTheorem.lean` by
-- `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `SzemerediTheorem`

Mirrored from `LiveLeanTriathlonSorry/SzemerediTheorem/All.lean` by `scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Nat Filter Set

@[well_defined if [∀ (n : ℕ), (A ∩ Set.Icc (0 : ℕ) n).Finite,
    Filter.IsBoundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) Filter.atTop fun (n : ℕ) ↦ HDiv.hDiv (α := ℝ) (↑(A ∩ Set.Icc (0 : ℕ) n).ncard : ℝ) (↑n : ℝ),
    Filter.IsCoboundedUnder (fun (x1 x2 : ℝ) ↦ x1 ≤ x2) Filter.atTop fun (n : ℕ) ↦ HDiv.hDiv (α := ℝ) (↑(A ∩ Set.Icc (0 : ℕ) n).ncard : ℝ) (↑n : ℝ)]
  by
    all_goals try wd_eventually
    wd_pointwise
    all_goals try wd_conds]
noncomputable def upperDensity (A : Set ℕ) : ℝ :=
  limsup (fun (n : ℕ) ↦ (A ∩ Icc 0 n).ncard / (↑n : ℝ)) atTop

@[AMS 05]
-- ported: `_root_.`, as `open Set` also finds `Set.upperDensity` of `FormalConjecturesForMathlib`
-- (imported through `WellDefinedMathlib`).
theorem szemeredi {A : Set ℕ} (h : 0 < _root_.upperDensity A) (n : ℕ) :
  ∃ a b : ℕ, b > 0 ∧ {a + k * b | k < n} ⊆ A := sorry

-- not refactored: needs an explicit default value (the density `|A ∩ [0, n]| / n` at `n = 0`);
-- postponed.
-- junk, benign: the density `|A ∩ [0, n]| / n` is junk (`0`) at `n = 0`, one term of a `limsup`.
-- The other conditions (finiteness, boundedness by `2`) hold.
#well_defined_obligations szemeredi
attribute [well_defined by all_goals try wd_eventually] szemeredi

end Main
