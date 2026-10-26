/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/LeanTriathlon/OreTheorem.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

/-! # LeanTriathlon: `OreTheorem`

Mirrored from `LiveLeanTriathlonSorry/OreTheorem/All.lean` by `old/scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

@[AMS 05]
theorem ore_theorem {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card α)
    (h : ∀ v w : α, v ≠ w → ¬G.Adj v w → Fintype.card α ≤ G.degree v + G.degree w) :
    G.IsHamiltonian := by sorry

#well_defined_obligations ore_theorem
attribute [well_defined] ore_theorem

end Main
