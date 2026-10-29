/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Analysis.RCLike.Basic
public import LiveLeanTriathlonSorry.Mathlib.Classical
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/Froda.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `Froda`

Mirrored from `LiveLeanTriathlonSorry/Froda/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

universe u

open Set Filter Topology

@[AMS 26]
theorem Real.countable_not_continuousAt (f : ℝ → ℝ) (h_mono : Monotone f) :
    {x | ¬ ContinuousAt f x}.Countable := by sorry

#well_defined_obligations Real.countable_not_continuousAt
attribute [well_defined] Real.countable_not_continuousAt

end Main
