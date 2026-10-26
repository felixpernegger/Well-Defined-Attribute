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
import WellDefinedBenchmarkNew

-- port: ported from `old/benchmark/FormalConjectures/GreensOpenProblems/37.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 37

What is the smallest subset of `ℕ` containing, for each `d = 1, …, N`,
an arithmetic progression of length `k` with common difference `d`?

*References:*
- [Ben Green's Open Problem 37](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.37)
- [Green & Tao, *The primes contain arbitrarily long arithmetic progressions* (arXiv:math/0404188)](https://arxiv.org/abs/math/0404188)
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/37.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

namespace Green37

open Set Filter
open scoped Asymptotics

/-- `A` contains an arithmetic progression of length `k` and common difference `d` for every `d ∈ {1, …, N}`. -/
@[well_defined]
def IsAPCover (A : Set ℕ) (N k : ℕ) : Prop := ∀ d, 1 ≤ d ∧ d ≤ N → Set.ContainsAP A k d

/-- The minimum size of a subset of `ℕ` that contains, for each `d = 1, …, N`,
an arithmetic progression of length `k` with common difference `d`. -/
@[well_defined]
noncomputable def m (N k : ℕ) : ℕ :=
  sInf { m | ∃ A : Finset ℕ, A.card = m ∧ IsAPCover (A : Set ℕ) N k }

-- `range (k * N)` contains the progressions `{0, d, …, (k - 1) d}` for `d ≤ N`.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff (N k : ℕ) : m N k if [] := by
-- |   intro N k; wd_unfold; simp only [iff_true]
-- |   refine ⟨⟨_, Finset.range (k * N), rfl, ?_⟩, ⟨0, fun _ _ => Nat.zero_le _⟩⟩
-- |   rintro d ⟨hd1, hdN⟩
-- |   refine ⟨0, ((Finset.range k).image (· * d) : Finset ℕ), ?_, ?_, ?_⟩
-- |   · intro x hx
-- |     simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
-- |     obtain ⟨n, hn, rfl⟩ := hx
-- |     simp only [Finset.coe_range, Set.mem_Iio]
-- |     exact lt_of_le_of_lt (Nat.mul_le_mul_left n hdN) (Nat.mul_lt_mul_of_pos_right hn (by omega))
-- |   · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
-- |       Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega) h),
-- |       Finset.card_range]
-- |   · ext x; simp

/--
Given a natural number `N`, what is the smallest size of a subset of `ℕ` that contains, for each `d = 1, …, N`,
an arithmetic progression of length `k` with common difference `d`.
-/
@[category research open, AMS 5 11]
theorem green_37 (N k : ℕ) :
    IsLeast { m | ∃ A : Finset ℕ, A.card = m ∧ IsAPCover (A : Set ℕ) N k }
      ((answer(sorry) : ℕ → ℕ → ℕ) N k) := by
  sorry

#well_defined_obligations green_37
attribute [well_defined] green_37

/--
Asymptotic version: determine the asymptotic behavior of `m(N, k)` as `N` grows.
The solver should determine a function `f : ℕ → ℕ → ℝ` such that, for each `k`,
`f k` eventually equals `(fun N ↦ (m N k : ℝ))`.
-/
@[category research open, AMS 5 11]
theorem green_37_asymptotic (k : ℕ) :
    ∀ᶠ N in atTop, (m N k : ℝ) = (answer(sorry) : ℕ → ℕ → ℝ) k N := by
  sorry

#well_defined_obligations green_37_asymptotic
attribute [well_defined] green_37_asymptotic

/-- Determine, for each `k`, the asymptotic equivalence class (theta) of `m(N, k)` as `N` grows. -/
@[category research open, AMS 5 11]
theorem green_37_theta (k : ℕ) :
    (fun N ↦ (m N k : ℝ)) =Θ[atTop] (answer(sorry) : ℕ → ℕ → ℝ) k := by
  sorry

#well_defined_obligations green_37_theta
attribute [well_defined] green_37_theta

/-- Determine an upper bound (big O) for `m(N, k)`. -/
@[category research open, AMS 5 11]
theorem green_37_bigO (k : ℕ) :
    (fun N ↦ (m N k : ℝ)) =O[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations green_37_bigO
attribute [well_defined] green_37_bigO

/-- Determine a strict upper bound (little o) for `m(N, k)`. -/
@[category research open, AMS 5 11]
theorem green_37_littleO (k : ℕ) :
    (fun N ↦ (m N k : ℝ)) =o[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations green_37_littleO
attribute [well_defined] green_37_littleO

end Green37
