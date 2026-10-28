/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Integer part of area of a regular polygon with $n$ sides each of length 1

The area of a regular $n$-gon with side length 1 is given by
$\frac{n}{4} \cot(\pi / n) = \frac{n}{4 \tan(\pi / n)}$.

*References:*
- [A064313](https://oeis.org/A064313)
-/

/-! Mirrored from `FormalConjectures/OEIS/64313.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA64313

/-- The exact area of a regular $n$-gon with side length 1. -/
@[well_defined for body]
noncomputable def area (n : ℕ) : ℝ :=
  (n : ℝ) / (4 * Real.tan (Real.pi / (n : ℝ)))

-- A regular `n`-gon needs `n ≥ 3`: at `n = 1, 2` the `tan` is `tan π = 0` and `tan (π / 2)`.
well_defined_iff (n : ℕ) : area n if 3 ≤ n := by
  intro n
  wd_unfold
  constructor
  · rintro ⟨h0, hc, ht⟩
    by_contra h
    interval_cases n
    · simp at h0
    · simp [Real.tan_pi] at ht
    · norm_num [Real.cos_pi_div_two] at hc
  · intro h
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast h
    have hpos : 0 < Real.pi / n := by positivity
    have hlt : Real.pi / n < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    have hc : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    have ht : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt
    exact ⟨by positivity, hc.ne', by positivity⟩

/-- The area of a regular `n`-gon, `n ≥ 3`, is positive. -/
theorem area_pos {n : ℕ} (h : 3 ≤ n) : 0 < area n := by
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast h
  have hpos : 0 < Real.pi / n := by positivity
  have hlt : Real.pi / n < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have ht : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt
  unfold area
  positivity

/-- Integer part of area of a regular polygon with $n$ sides each of length 1. -/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  (Int.floor (area n)).toNat

well_defined_iff (n : ℕ) : a n if 3 ≤ n := by
  intro n
  wd_unfold
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, Int.floor_nonneg.mpr (area_pos h).le⟩

@[category test, AMS 51]
theorem a_1 : a 1 = 0 := by
  dsimp [a, area]
  have h : Real.pi / ((1 : ℕ) : ℝ) = Real.pi := by norm_num
  rw [h, Real.tan_pi]
  norm_num

@[category test, AMS 51]
theorem a_2 : a 2 = 0 := by
  dsimp [a, area]
  rw [Real.tan_pi_div_two]
  norm_num

@[category test, AMS 51]
theorem a_3 : a 3 = 0 := by
  dsimp [a, area]
  rw [Real.tan_pi_div_three]
  have hf : Int.floor ((3 : ℝ) / (4 * Real.sqrt 3)) = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    have h_sqrt : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    constructor
    · positivity
    · have : (3 : ℝ) < 4 * Real.sqrt 3 := by linarith
      exact (div_lt_one (by positivity)).mpr this
  rw [hf]
  rfl

@[category test, AMS 51]
theorem a_4 : a 4 = 1 := by
  dsimp [a, area]
  have h : (4 : ℝ) / (4 * Real.tan (Real.pi / 4)) = 1 := by
    rw [Real.tan_pi_div_four]
    ring
  rw [h]
  have hf : Int.floor (1 : ℝ) = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  rw [hf]
  rfl

@[category test, AMS 51]
theorem a_6 : a 6 = 2 := by
  dsimp [a, area]
  rw [Real.tan_pi_div_six]
  have h_eq : (6 : ℝ) / (4 * (1 / Real.sqrt 3)) = 3 * Real.sqrt 3 / 2 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    ring
  rw [h_eq]
  have hf : Int.floor (3 * Real.sqrt 3 / 2) = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
    have hle : (4 / 3 : ℝ) ≤ Real.sqrt 3 := by
      have : (4 / 3 : ℝ) ^ 2 ≤ 3 := by norm_num
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr this
    have hlt : Real.sqrt 3 < 2 := by
      have : (3 : ℝ) < 2 ^ 2 := by norm_num
      exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr this
    constructor <;> linarith
  rw [hf]
  rfl

/--
"Usually (perhaps always?) $\lfloor n^2 / (4\pi) - \pi / 12 \rfloor$ for a polygon of circumference $n$.
Note that the area of a circle with circumference $C$ is $C^2 / (4\pi)$."
-/
@[category research open, AMS 51]
theorem conjecture (n : ℕ) (hn : 3 ≤ n) :
    a n = (Int.floor ((n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12)).toNat := by
  sorry

#well_defined_obligations conjecture
prove_well_defined conjecture by
  all_goals first
    | positivity
    | (have hn : (3 : ℝ) ≤ n := by exact_mod_cast ‹3 ≤ n›
       have hp := Real.pi_pos
       have hp4 := Real.pi_le_four
       apply Int.floor_nonneg.mpr
       rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by positivity)]
       nlinarith [mul_self_le_mul_self hp.le hp4,
         mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3) hn])

end OeisA64313
