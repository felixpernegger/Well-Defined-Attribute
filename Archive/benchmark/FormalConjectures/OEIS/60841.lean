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
# Numerator of $1/\det(M)$ for $M[i,j] = 1/\operatorname{lcm}(i,j)$

Numerator of $1/\det(M)$ where $M$ is the $n \times n$ matrix with
$M[i,j] = 1/\operatorname{lcm}(i,j)$.

*References:*
- [A060841](https://oeis.org/A060841)-/

/-! Mirrored from `FormalConjectures/OEIS/60841.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA60841

/-- The $n \times n$ matrix with entry $(i,j)$ equal to
$1/\operatorname{lcm}(i+1, j+1)$ over $\mathbb{Q}$. -/
@[well_defined for body]
def lcmMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n ↦ 1 / ((Nat.lcm (i.val + 1) (j.val + 1) : ℚ))

-- The lcm of two positive numbers is positive.
well_defined_iff (n : ℕ) : lcmMatrix n if [] := by
  intro n
  wd_unfold
  simp only [iff_true]
  intros
  exact Nat.cast_ne_zero.2 (Nat.lcm_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))

/-- Numerator of $1/\det(M)$ where $M$ is the $n \times n$ matrix with
$M[i,j] = 1/\operatorname{lcm}(i+1,j+1)$. -/
@[well_defined for body]
def a (n : ℕ) : ℤ :=
  ((lcmMatrix n).det)⁻¹.num

@[category test, AMS 11 15]
theorem a_1 : a 1 = 1 := by
  decide +kernel

@[category test, AMS 11 15]
theorem a_2 : a 2 = 4 := by
  decide +kernel

@[category test, AMS 11 15]
theorem a_3 : a 3 = 18 := by
  decide +kernel

@[category test, AMS 11 15]
theorem a_4 : a 4 = 144 := by
  decide +kernel

@[category test, AMS 11 15]
theorem a_5 : a 5 = 900 := by
  decide +kernel

/-- The exceptional values of $n$ where $1/\det(M)$ is conjectured to be an integer. -/
@[well_defined for body]
def integerDetN : Set ℕ :=
  Set.Icc 1 34 ∪ {36, 38}

/--
"Conjecture: $1/\det(M)$ is an integer only for n: 1 to 34, 36 and 38.
All denominators are powers of two (A000079). - _Robert G. Wilson v_, Aug 02 2015"-/
@[category research open, AMS 11 15]
theorem conjecture :
    (∀ n : ℕ, 1 ≤ n → (((lcmMatrix n).det)⁻¹.den = 1 ↔ n ∈ integerDetN)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, ((lcmMatrix n).det)⁻¹.den = 2 ^ k) := by
  sorry

#well_defined_obligations conjecture
prove_well_defined conjecture by
  -- sorry: Smith's determinant: `lcmMatrix n = D⁻¹ G D⁻¹` with `D = diag(1, …, n)` and the gcd
  -- matrix `G`, so its determinant is `∏ k ≤ n, φ k / (n !) ^ 2 ≠ 0`.
  all_goals sorry

end OeisA60841
