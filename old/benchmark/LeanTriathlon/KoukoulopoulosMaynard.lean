/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/

import Mathlib
import LiveLeanTriathlonSorry.Util.Attributes
import WellDefinedBenchmark

/-! # LeanTriathlon: `KoukoulopoulosMaynard`

Mirrored from `LiveLeanTriathlonSorry/KoukoulopoulosMaynard/All.lean` by `old/scripts/leantriathlon.py`, then
maintained by hand (edits marked `-- ported:`). See `old/benchmark/README.md` for the source
and the markers, and `old/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

section Main

open MeasureTheory Set Nat

@[AMS 11]
theorem koukoulopoulos_maynard {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    (∀ᵐ (x : ℝ), {(p, q) : ℕ × ℕ | p.Coprime q ∧ |x - p / (↑q : ℝ)|
      < f q / (↑q : ℝ)}.Finite) ↔ Summable fun n ↦ φ n * f n / (↑n : ℝ) := sorry

-- junk, benign: at `q = 0` coprimality forces `(p, q) = (1, 0)`, and `|x - 1 / 0| < f 0 / 0` is
-- `|x| < 0`, false: the junk pair never enters the set. The `n = 0` summand `φ 0 * f 0 / 0` is
-- one term and does not affect summability.
#well_defined_obligations koukoulopoulos_maynard
prove_well_defined koukoulopoulos_maynard

end Main
