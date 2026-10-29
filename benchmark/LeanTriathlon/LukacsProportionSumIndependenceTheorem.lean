/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/LukacsProportionSumIndependenceTheorem.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `LukacsProportionSumIndependenceTheorem`

Mirrored from `LiveLeanTriathlonSorry/LukacsProportionSumIndependenceTheorem/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open MeasureTheory ProbabilityTheory

@[AMS 60]
theorem lukacs_proportion_sum_independence_iff
    {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} [IsProbabilityMeasure P]
    {X Y : Omega → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXY : IndepFun X Y P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hXnd : ¬∃ c, ∀ᵐ ω ∂P, X ω = c)
    (hYnd : ¬∃ c, ∀ᵐ ω ∂P, Y ω = c) :
    IndepFun (fun ω => X ω / (X ω + Y ω)) (fun ω => X ω + Y ω) P ↔
    ∃ alpha gamma r : ℝ,
      0 < alpha ∧ 0 < gamma ∧ 0 < r ∧
      HasLaw X (gammaMeasure alpha r) P ∧
      HasLaw Y (gammaMeasure gamma r) P := by sorry

-- not refactored: needs an explicit default value (`X ω / (X ω + Y ω)` where `X ω + Y ω = 0`, a
-- null set); postponed.
-- junk, benign: `X ω / (X ω + Y ω)` is junk only where `X ω + Y ω = 0`, a null set by `hXpos`,
-- `hYpos`; independence does not see null sets.
#well_defined_obligations lukacs_proportion_sum_independence_iff
attribute [well_defined] lukacs_proportion_sum_independence_iff

end Main
