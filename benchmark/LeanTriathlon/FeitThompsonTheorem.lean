/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/FeitThompsonTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `FeitThompsonTheorem`

Mirrored from `LiveLeanTriathlonSorry/FeitThompsonTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open Set Function Nat

universe u

@[AMS 20]
theorem feit_thompson {G : Type u} [Fintype G] [Group G] (h : Odd (Fintype.card G)) :
    IsSolvable G := by sorry

#well_defined_obligations feit_thompson
attribute [well_defined] feit_thompson

end Main
