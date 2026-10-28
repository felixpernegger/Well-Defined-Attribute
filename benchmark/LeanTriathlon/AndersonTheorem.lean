/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import Mathlib.Tactic.Attr.Register
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.Pointwise
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.InnerRegular
import LiveLeanTriathlonSorry.Mathlib.MeasureTheory.IsEssBdd
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/LeanTriathlon/AndersonTheorem.lean` by
-- `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `AndersonTheorem`

Mirrored from `LiveLeanTriathlonSorry/AndersonTheorem/All.lean` by `Archive/scripts/benchmark.py`,
then maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the
source and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

-- ported: the upstream file imports `LiveLeanTriathlonSorry.BrunnMinkowski.All`; its imports are inlined above.

section Background

open Classical

open MeasureTheory Set

open scoped Pointwise ENNReal

@[well_defined]
abbrev RSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

end Background

section Main

open NNReal Set MeasureTheory Measure Filter Classical

open scoped Pointwise ENNReal

@[AMS 26]
theorem anderson {n : ℕ} (hn : 0 < n) {c : ℝ} {y : RSpace n} {E : Set (RSpace n)} {f : (RSpace n) → ℝ}
    (E_symm : E = -E) (E_convex : Convex ℝ E)
    (f_nonneg : ∀ x, 0 ≤ f x) (f_symm : ∀ x, f (-x) = f x)
    (f_int : Integrable f volume) (f_unimodal : ∀ t, 0 ≤ t → Convex ℝ (f ⁻¹' (Ici t)))
    (hc : 0 ≤ c ∧ c ≤ 1) :
    ∫ x in E, f (x + y) ≤ ∫ x in E, f (x + c • y) := by sorry

#well_defined_obligations anderson
attribute [well_defined by
  all_goals try wd_lt_tactics
  · exact (f_int.comp_add_right y).restrict
  · exact (f_int.comp_add_right (c • y)).restrict
  ] anderson

end Main
