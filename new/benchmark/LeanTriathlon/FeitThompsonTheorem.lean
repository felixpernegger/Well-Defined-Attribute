/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/FeitThompsonTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `FeitThompsonTheorem`

Mirrored from `LiveLeanTriathlonSorry/FeitThompsonTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Set Function Nat

universe u

@[AMS 20]
theorem feit_thompson {G : Type u} [Fintype G] [Group G] (h : Odd (Fintype.card G)) :
    IsSolvable G := by sorry

#well_defined_obligations feit_thompson
attribute [well_defined] feit_thompson

end Main
