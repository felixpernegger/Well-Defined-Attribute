/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib.Tactic.Attr.Register
public import LiveLeanTriathlonSorry.Util.Attributes
public import LiveLeanTriathlonSorry.Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Div.Basic
public import LiveLeanTriathlonSorry.Mathlib.Data.Nat.Lcm
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/LeastCommonMultipleLowerBound.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `LeastCommonMultipleLowerBound`

Mirrored from `LiveLeanTriathlonSorry/LeastCommonMultipleLowerBound/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

@[AMS 11]
theorem Nat.LCM_lower_bound (n : ℕ) (hn : 7 ≤ n) : 2 ^ n ≤ LCM n := sorry

#well_defined_obligations Nat.LCM_lower_bound
attribute [well_defined] Nat.LCM_lower_bound

end Main
