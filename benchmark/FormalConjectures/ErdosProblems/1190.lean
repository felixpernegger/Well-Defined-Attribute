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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1190.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1190

*References:*
- [erdosproblems.com/1190](https://www.erdosproblems.com/1190)
- [BFV13] de la Bretèche, Régis and Ford, Kevin and Vandehey, Joseph, *On non-intersecting
  arithmetic progressions*. Acta Arith. (2013), 381-392.
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1190.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Real

open scoped Topology

namespace Erdos1190

/--
$\epsilon_m$ is the supremum of $\sum \frac{1}{n_i}$ over all finite sequences
$m<n_1<\cdots<n_k$ for which there exist congruences $a_i\pmod{n_i}$ such that no integer
satisfies two such congruences.
-/
@[well_defined if [∀ (s : ℝ) (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) → (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬∃ (x : ℤ), x ≡ a n [ZMOD (↑n : ℤ)] ∧ x ≡ a n' [ZMOD (↑n' : ℤ)]) → ∀ x ∈ S, (↑x : ℝ) ≠ (0 : ℝ),
    Set.Nonempty (α := ℝ) {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧ (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬∃ (x : ℤ), x ≡ a n [ZMOD (↑n : ℤ)] ∧ x ≡ a n' [ZMOD (↑n' : ℤ)]) ∧ ∑ n ∈ S, (↑n : ℝ)⁻¹ = s},
    BddAbove (α := ℝ) {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧ (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬∃ (x : ℤ), x ≡ a n [ZMOD (↑n : ℤ)] ∧ x ≡ a n' [ZMOD (↑n' : ℤ)]) ∧ ∑ n ∈ S, (↑n : ℝ)⁻¹ = s}]
  by all_goals try wd_conds]
noncomputable def eps (m : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, m < n) ∧
    (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) ∧
    (∑ n ∈ S, (n : ℝ)⁻¹) = s}

/--
Let
$$\epsilon_m=\max \sum \frac{1}{n_i}$$
where the maximum is taken over all finite sequences $m<n_1<\cdots<n_k$ for which there exist
congruences $a_i\pmod{n_i}$ such that no integer satisfies two such congruences.

Estimate $\epsilon_m$.

The resolution of [202] by GPT-5.4 Pro implies via the same reduction that
$$\epsilon_m=L(m)^{-1+o(1)},$$
where $L(m)=\exp(\sqrt{\log m\log\log m})$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1190.lean"]
theorem erdos_1190 : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    scaleL m ^ (-1 - ε : ℝ) < eps m ∧ eps m < scaleL m ^ (-1 + ε : ℝ) := by
  sorry

#well_defined_obligations erdos_1190
attribute [well_defined by all_goals try wd_eventually] erdos_1190

/--
Erdős [Er80] seems to credit Mirsky and Newman with the result that $\epsilon_m<1$, but gives no
reference.
-/
@[category research solved, AMS 5 11]
theorem erdos_1190.variants.lt_one (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (a : ℕ → ℤ)
    (hS : ∀ n ∈ S, m < n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 := by
  sorry

#well_defined_obligations erdos_1190.variants.lt_one
attribute [well_defined by
  intro x hx
  exact Nat.cast_ne_zero.mpr (by have := hS x hx; omega)
  ] erdos_1190.variants.lt_one

/--
He could not even decide whether $\epsilon_m\to 0$ as $m\to \infty$.
-/
@[category research solved, AMS 5 11]
theorem erdos_1190.variants.tendsto_zero : Tendsto eps atTop (𝓝 0) := by
  sorry

#well_defined_obligations erdos_1190.variants.tendsto_zero
attribute [well_defined by all_goals try wd_eventually] erdos_1190.variants.tendsto_zero

/--
The work of de la Bretèche, Ford, and Vandehey [BFV13] implies
$$L(m)^{-1+o(1)}< \epsilon_m < L(m)^{-\sqrt{3}/2+o(1)},$$
where $L(m)=\exp(\sqrt{\log m\log\log m})$. The lower bound is implicit in their construction.
-/
@[category research solved, AMS 5 11]
theorem erdos_1190.variants.lower_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    scaleL m ^ (-1 - ε : ℝ) < eps m := by
  sorry

#well_defined_obligations erdos_1190.variants.lower_bound
attribute [well_defined by all_goals try wd_eventually] erdos_1190.variants.lower_bound

/--
The work of de la Bretèche, Ford, and Vandehey [BFV13] implies
$$L(m)^{-1+o(1)}< \epsilon_m < L(m)^{-\sqrt{3}/2+o(1)},$$
where $L(m)=\exp(\sqrt{\log m\log\log m})$. The upper bound follows immediately from their upper
bound as reported in [202] and partial summation.
-/
@[category research solved, AMS 5 11]
theorem erdos_1190.variants.upper_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    eps m < scaleL m ^ (-(sqrt 3 / 2) + ε : ℝ) := by
  sorry

#well_defined_obligations erdos_1190.variants.upper_bound
attribute [well_defined by all_goals try wd_eventually] erdos_1190.variants.upper_bound

end Erdos1190
