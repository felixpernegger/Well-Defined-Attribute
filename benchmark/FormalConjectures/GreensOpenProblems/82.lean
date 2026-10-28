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

-- port: ported from `Archive/benchmark/FormalConjectures/GreensOpenProblems/82.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ben Green's Open Problem 82

*References:*
- [Ben Green's Open Problem 82](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.82)
- [An improved lower bound for a problem of Littlewood on the zeros of cosine polynomials](https://arxiv.org/abs/2407.16075) (Bedert, 2025)
- [Cosine polynomials with few zeros](https://arxiv.org/abs/2005.01695) (Juškevičius & Sahasrabudhe, 2020)
-/

/-! Mirrored from `FormalConjectures/GreensOpenProblems/82.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/GreensOpenProblems/RESULTS.md` for the triage. -/

open Filter Real Set
open scoped Finset

namespace Green82

/-- The minimum number of zeros in $[0,1)$ of $\sum_{a \in A} \cos(2\pi a\theta)$
over all sets $A \subset \mathbb{Z}$ of size $n$. -/
@[well_defined if [∀ (A : { A : Finset ℤ // #A = (↑n : ℕ) }), Set.Finite (α := ℝ) {θ : ℝ | θ ∈ Ico (0 : ℝ) (1 : ℝ) ∧ ∑ a ∈ (↑A : Finset ℤ), cos ((2 : ℝ) * π * (↑a : ℝ) * θ) = (0 : ℝ)}]
  by all_goals try wd_conds]
noncomputable def minZeros (n : ℕ+) : ℕ∞ :=
  ⨅ A : {A : Finset ℤ // A.card = n},
    ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A.val, cos (2 * π * a * θ) = 0} : Set ℝ).ncard

/-- Let $A \subset \mathbb{Z}$ be a set of size $n$. For how many $\theta \in \mathbb{R}/\mathbb{Z}$
must we have $\sum_{a \in A} \cos(2\pi a\theta) = 0$? The answer is the function `minZeros`. -/
@[category research open, AMS 11 42]
theorem green_82 : (answer(sorry) : ℕ+ → ℕ∞) = minZeros := by
  sorry

#well_defined_obligations green_82
-- port: the trivial obligation of the old `wd_split` is closed by the discharger now.
attribute [well_defined by
  -- sorry: for `#A = n ≥ 1`, `∑ a ∈ A, cos (2π a θ)` is a nonzero trigonometric polynomial (its
  -- Fourier coefficient at `max |a|` is positive), so it has finitely many zeros in `[0, 1)`.
  sorry
  ] green_82

/-- Lower bound: every set has at least $(\log \log n)^{1-o(1)}$ zeros. -/
@[category research solved, AMS 11 42]
theorem green_82_lower_bound :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, ∀ A : Finset ℤ, A.card = n →
        (⌊(Real.log (Real.log n)) ^ (1 - |o n|)⌋₊ : ℕ∞) ≤
        ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, cos (2 * π * a * θ) = 0} : Set ℝ).ncard := by
  sorry

-- junk, benign: inside `∀ᶠ n in atTop`: `log n`, `log (log n)` are junk for `n ≤ 2`
-- (`log (log n) ≤ 0`, so the `rpow` and the `⌊·⌋₊` see negative arguments), and at `n = 0` the
-- zero set of the empty sum is all of `[0, 1)`, infinite, so its `ncard` is `0`. All small `n`,
-- invisible to `atTop`.
#well_defined_obligations green_82_lower_bound
attribute [well_defined by all_goals try wd_eventually] green_82_lower_bound

/-- Upper bound: there exists $A$ with at most $C(n \log n)^{2/3}$ zeros. -/
@[category research solved, AMS 11 42]
theorem green_82_upper_bound :
    ∃ C > 0, ∀ n ≥ 1, ∃ A : Finset ℤ, A.card = n ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, cos (2 * π * a * θ) = 0} : Set ℝ).ncard ≤
      (⌊C * (n * Real.log n) ^ (2 / 3 : ℝ)⌋₊ : ℕ∞) := by
  sorry

#well_defined_obligations green_82_upper_bound
attribute [well_defined by
  all_goals first
    | exact Nat.cast_pos.2 ‹n ≥ 1›
    | positivity
    | exact mul_nonneg ‹C > 0›.le (Real.rpow_nonneg (by positivity) _)
    -- sorry: for `#A = n ≥ 1`, `∑ a ∈ A, cos (2π a θ)` is a nonzero trigonometric polynomial (its
    -- Fourier coefficient at `max |a|` is positive), so it has finitely many zeros in `[0, 1)`.
    | sorry
  ] green_82_upper_bound

end Green82
