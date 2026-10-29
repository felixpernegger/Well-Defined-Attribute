/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/OreTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `OreTheorem`

Mirrored from `LiveLeanTriathlonSorry/OreTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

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
