/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/GrushkoTheorem.lean` by
-- `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `GrushkoTheorem`

Mirrored from `LiveLeanTriathlonSorry/GrushkoTheorem/All.lean` by `Archive/scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open Group Monoid.Coprod

instance grushko' {G H : Type*} [Group G] [Group H] [FG G] [FG H] : FG (G ∗ H) := sorry

@[AMS 20]
theorem grushko {G H : Type*} [Group G] [Group H] [FG G] [FG H] :
  rank (G ∗ H) = rank G + rank H := by sorry

#well_defined_obligations grushko
attribute [well_defined] grushko

end Main
