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
# Nearest integer to $n/\sqrt{2}$

Nearest integer to $n/\sqrt{2}$, defined by $\lfloor n/\sqrt{2} + 1/2 \rfloor$.

*References:*
- [A049473](https://oeis.org/A049473)-/

/-! Mirrored from `FormalConjectures/OEIS/49473.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA49473

/-- Nearest integer to $n/\sqrt{2}$. -/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  (Int.floor ((n : ℝ) / Real.sqrt 2 + 1 / 2)).toNat

-- `√2 ≠ 0`, and the argument of `toNat` is the floor of a nonnegative number.
well_defined_iff (n : ℕ) : a n if [] := by
  intro n
  wd_unfold
  simp only [iff_true]
  exact ⟨by norm_num, by positivity, by norm_num, Int.floor_nonneg.mpr (by positivity)⟩

/-- `a` is monotone. -/
theorem a_mono {m n : ℕ} (h : m ≤ n) : a m ≤ a n := by
  unfold a
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Int.toNat_le_toNat (Int.floor_mono (by gcongr))

/-- `a n ≥ 1` for `n ≥ 1` (`1 / √2 + 1 / 2 ≥ 1`). -/
theorem one_le_a {n : ℕ} (h : 1 ≤ n) : 1 ≤ a n := by
  unfold a
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < √2 := by positivity
  have : (1 : ℤ) ≤ ⌊(n : ℝ) / √2 + 1 / 2⌋ := by
    rw [Int.le_floor]
    have : (1 : ℝ) / 2 ≤ n / √2 := by
      rw [le_div_iff₀ hs0]
      nlinarith
    push_cast
    linarith
  omega

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  dsimp [a]
  have h : ((0 : ℕ) : ℝ) / Real.sqrt 2 + 1 / 2 = (1 / 2 : ℝ) := by
    simp
  rw [h]
  have hf : Int.floor (1 / 2 : ℝ) = 0 := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  rw [hf]
  rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  unfold a
  have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1]
  have h_sqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hf : Int.floor ((1 : ℝ) / Real.sqrt 2 + 1 / 2) = 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
        rw [div_le_div_iff₀ (by norm_num) h_sqrt_pos]
        linarith
      linarith
    · have hlt : (2 / 3 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have : 1 / Real.sqrt 2 < (3 / 2 : ℝ) := by
        rw [div_lt_iff₀ h_sqrt_pos]
        linarith
      linarith
  rw [hf]
  rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  unfold a
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  have h_sqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hf : Int.floor ((2 : ℝ) / Real.sqrt 2 + 1 / 2) = 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : Real.sqrt 2 ≤ 4 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have : (1 / 2 : ℝ) ≤ 2 / Real.sqrt 2 := by
        rw [div_le_div_iff₀ (by norm_num) h_sqrt_pos]
        linarith
      linarith
    · have hlt : (4 / 3 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have : 2 / Real.sqrt 2 < (3 / 2 : ℝ) := by
        rw [div_lt_iff₀ h_sqrt_pos]
        linarith
      linarith
  rw [hf]
  rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  unfold a
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]
  have h_sqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hf : Int.floor ((3 : ℝ) / Real.sqrt 2 + 1 / 2) = 2 := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have : (3 / 2 : ℝ) ≤ 3 / Real.sqrt 2 := by
        rw [div_le_div_iff₀ (by norm_num) h_sqrt_pos]
        linarith
      linarith
    · have hlt : (6 / 5 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have : 3 / Real.sqrt 2 < (5 / 2 : ℝ) := by
        rw [div_lt_iff₀ h_sqrt_pos]
        linarith
      linarith
  rw [hf]
  rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by
  unfold a
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4]
  have h_sqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hf : Int.floor ((4 : ℝ) / Real.sqrt 2 + 1 / 2) = 3 := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : Real.sqrt 2 ≤ 8 / 5 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have : (5 / 2 : ℝ) ≤ 4 / Real.sqrt 2 := by
        rw [div_le_div_iff₀ (by norm_num) h_sqrt_pos]
        linarith
      linarith
    · have hlt : (8 / 7 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have : 4 / Real.sqrt 2 < (7 / 2 : ℝ) := by
        rw [div_lt_iff₀ h_sqrt_pos]
        linarith
      linarith
  rw [hf]
  rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 4 := by
  unfold a
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h5]
  have h_sqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hf : Int.floor ((5 : ℝ) / Real.sqrt 2 + 1 / 2) = 4 := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : Real.sqrt 2 ≤ 10 / 7 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have : (7 / 2 : ℝ) ≤ 5 / Real.sqrt 2 := by
        rw [div_le_div_iff₀ (by norm_num) h_sqrt_pos]
        linarith
      linarith
    · have hlt : (10 / 9 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have : 5 / Real.sqrt 2 < (9 / 2 : ℝ) := by
        rw [div_lt_iff₀ h_sqrt_pos]
        linarith
      linarith
  rw [hf]
  rfl

/-- $\zeta(3)$ (Apéry's constant). -/
@[well_defined for body]
noncomputable def zetaThreeReal : ℝ :=
  (riemannZeta 3).re

/-- Let $s(n) = \zeta(3) - \sum_{k=1}^{n} 1/k^3$. -/
@[well_defined for body]
noncomputable def s (n : ℕ) : ℝ :=
  zetaThreeReal - ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℝ) ^ 3)

-- `ζ` is evaluated at `3 ≠ 1`, and `(k + 1) ^ 3 ≠ 0`.
well_defined_iff (n : ℕ) : s n if [] := by
  intro n
  wd_unfold
  simp only [iff_true]
  exact ⟨by norm_num, fun x _ => by positivity⟩

/-- A001953: Nonhomogeneous Beatty sequence $\lfloor (k + 1/2)\sqrt{2} \rfloor$ for $k \ge 0$. -/
@[well_defined for body]
def A001953 : Set ℕ :=
  {n | ∃ k : ℕ, n = (Int.floor (((k : ℝ) + 1 / 2) * Real.sqrt 2)).toNat}

-- The argument of `toNat` is the floor of a nonnegative number.
well_defined_iff : A001953 if [] := by
  wd_unfold
  simp only [iff_true]
  exact ⟨fun _ _ => by norm_num, fun _ _ => by norm_num,
    fun _ _ => Int.floor_nonneg.mpr (by positivity)⟩

/-- A001954: Nonhomogeneous Beatty sequence $\lfloor (k + 1/2)(2 + \sqrt{2}) \rfloor$ for $k \ge 0$. -/
@[well_defined for body]
def A001954 : Set ℕ :=
  {n | ∃ k : ℕ, n = (Int.floor (((k : ℝ) + 1 / 2) * (2 + Real.sqrt 2))).toNat}

-- The argument of `toNat` is the floor of a nonnegative number.
well_defined_iff : A001954 if [] := by
  wd_unfold
  simp only [iff_true]
  exact ⟨fun _ _ => by norm_num, fun _ _ => by norm_num,
    fun _ _ => Int.floor_nonneg.mpr (by positivity)⟩

/--
Let $s(n) = \zeta(3) - \sum_{k=1}^n \frac{1}{k^3}$.
Conjecture: for $n \ge 1$, $s(a(n)) < \frac{1}{n^2} < s(a(n)-1)$, and the difference sequence of
A049473 consists solely of $0$'s and $1$'s, in positions given by the nonhomogeneous Beatty
sequences A001954 and A001953, respectively.
- Clark Kimberling, Oct 05 2014
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a049473-zeta3-beatty/blob/b3a74bf/lean/OeisA49473FC.lean#L667-L673"]
theorem conjecture :
    (∀ n : ℕ, 1 ≤ n → s (a n) < 1 / (n : ℝ) ^ 2 ∧ 1 / (n : ℝ) ^ 2 < s (a n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      let diff : ℕ := a n - a (n - 1)
      (diff = 0 ↔ n - 1 ∈ A001954) ∧ (diff = 1 ↔ n - 1 ∈ A001953)) := by
  sorry

#well_defined_obligations conjecture
prove_well_defined conjecture by
  all_goals first
    | exact a_mono (Nat.sub_le _ _)
    | exact one_le_a ‹_›
    | exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))

end OeisA49473
