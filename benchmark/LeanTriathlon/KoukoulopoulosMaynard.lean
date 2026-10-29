/-
Copyright (c) 2026 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Numina Team
-/
module

public import Mathlib
public import LiveLeanTriathlonSorry.Util.Attributes
public import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/LeanTriathlon/KoukoulopoulosMaynard.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

/-! # LeanTriathlon: `KoukoulopoulosMaynard`

Mirrored from `LiveLeanTriathlonSorry/KoukoulopoulosMaynard/All.lean` by `scripts/benchmark.py`, then
maintained by hand (edits marked `-- ported:`). See `Archive/benchmark/README.md` for the source
and the markers, and `Archive/benchmark/LeanTriathlon/RESULTS.md` for the triage.
-/

@[expose] public section

section Main

open MeasureTheory Set Nat

@[AMS 11]
theorem koukoulopoulos_maynard {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    (∀ᵐ (x : ℝ), {(p, q) : ℕ × ℕ | p.Coprime q ∧ |x - p / (↑q : ℝ)|
      < f q / (↑q : ℝ)}.Finite) ↔ Summable fun n ↦ φ n * f n / (↑n : ℝ) := sorry

-- refactored: see `koukoulopoulos_maynard.refactored` (certified) and
-- `koukoulopoulos_maynard.iff_refactored`.
-- junk, benign: at `q = 0` coprimality forces `(p, q) = (1, 0)`, and `|x - 1 / 0| < f 0 / 0` is
-- `|x| < 0`, false: the junk pair never enters the set. The `n = 0` summand `φ 0 * f 0 / 0` is
-- one term and does not affect summability.
#well_defined_obligations koukoulopoulos_maynard
attribute [well_defined by all_goals try wd_eventually] koukoulopoulos_maynard


/-- `koukoulopoulos_maynard` without junk values: the guard `0 < q` comes first in the set, and the
series starts at `n = 1`. Equivalent to `koukoulopoulos_maynard`
(`koukoulopoulos_maynard.iff_refactored`). -/
theorem koukoulopoulos_maynard.refactored {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    (∀ᵐ (x : ℝ), {(p, q) : ℕ × ℕ | 0 < q ∧ p.Coprime q ∧ |x - p / (↑q : ℝ)|
      < f q / (↑q : ℝ)}.Finite) ↔
      Summable fun n : ℕ ↦ φ (n + 1) * f (n + 1) / ((n : ℝ) + 1) := sorry

#well_defined_obligations koukoulopoulos_maynard.refactored
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals exact Nat.cast_ne_zero.2 (by omega)
  ] koukoulopoulos_maynard.refactored

theorem koukoulopoulos_maynard.iff_refactored :
    type_of% @koukoulopoulos_maynard ↔ type_of% @koukoulopoulos_maynard.refactored := by
  -- The sets agree: `(1, 0)` is the only coprime pair with `q = 0`, and `|x - 1 / 0| < f 0 / 0`
  -- is `|x| < 0`. The series agree up to the first term.
  have hset : ∀ (f : ℕ → ℝ) (x : ℝ),
      {(p, q) : ℕ × ℕ | p.Coprime q ∧ |x - p / (↑q : ℝ)| < f q / (↑q : ℝ)} =
        {(p, q) : ℕ × ℕ | 0 < q ∧ p.Coprime q ∧ |x - p / (↑q : ℝ)| < f q / (↑q : ℝ)} := by
    intro f x
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hc, hlt⟩
      refine ⟨Nat.pos_of_ne_zero ?_, hc, hlt⟩
      rintro rfl
      simp only [Nat.cast_zero, div_zero, sub_zero] at hlt
      exact absurd hlt (not_lt.2 (abs_nonneg x))
    · exact fun h => h.2
  have hsum : ∀ f : ℕ → ℝ, (Summable fun n ↦ φ n * f n / (↑n : ℝ)) ↔
      Summable fun n : ℕ ↦ φ (n + 1) * f (n + 1) / ((n : ℝ) + 1) := by
    intro f
    rw [← summable_nat_add_iff 1]
    simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · intro H f hf
    simpa only [hset, hsum] using H hf
  · intro H f hf
    simpa only [hset, hsum] using H hf

end Main
