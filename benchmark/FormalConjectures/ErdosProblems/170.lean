/-
Copyright 2025 The Formal Conjectures Authors.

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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/170.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 170

*Reference:* [erdosproblems.com/170](https://www.erdosproblems.com/170)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/170.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped Topology

namespace Erdos170

/-- An $N$-perfect ruler is a finite subset $A \subseteq \mathbb{N}$ (the marks), such that each
positive integer $k \leq N$ can be measured, that is, expressed as a difference $k = a_1 - a_0$
with $a_0, a_1 \in A$. The set $A$ is then also called a difference basis w.r.t. $N$. -/
-- port: the dumped condition `∀ k ∈ range (N + 1), ∀ a₀ ∈ A, ∀ a₁ ∈ A, a₀ ≤ a₁` is false for
-- every `A` with two marks, which made `PerfectRulersLengthN` and `F` unusable; dropped.
-- junk, benign: `a₁ - a₀` is truncated in `ℕ`, but this never changes the truth value: for
-- `k ≥ 1`, `k = a₁ - a₀` forces `a₀ < a₁`, and `k = 0` is measured by `a₀ = a₁` either way.
@[well_defined, reducible]
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ᵉ (a₀ ∈ A) (a₁ ∈ A), k = a₁ - a₀

/-- We define the set of all $N$-perfect rulers $A$ of length $N$, i.e.
subsets $A \subseteq \{0, \dots, N\}$, s.t. $A$ is $N$-perfect.
This is also called a restricted difference basis w.r.t. $N$. -/
@[well_defined]
def PerfectRulersLengthN (N : ℕ) :
    Finset (Finset ℕ) := (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- The trivial ruler with all marks $\{0, \dots, N\}$. -/
@[well_defined]
abbrev TrivialRuler (N : ℕ) : Finset ℕ := Finset.range (N+1)

/-- Sanity Check: the trivial ruler is actually a perfect ruler if $K \geq N$ -/
@[category API, AMS 5]
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N := by
    simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset, Finset.range_subset]
    exact ⟨by simp, fun k hk => ⟨0, by simp, k, hk, rfl⟩⟩

/-- We define a function `F N` as the minimum cardinality of an `N`-perfect ruler of length `N`. -/
@[well_defined]
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

/-- The problem is to determine the limit of the sequence $\frac{F(N)}{\sqrt{N}}$ as $N \to \infty$. -/
@[category research open, AMS 5]
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 answer(sorry)) := by sorry

#well_defined_obligations erdos170
attribute [well_defined by all_goals try wd_eventually] erdos170

-- port: a bound for the obligations of `lower_bound` (`sSup` of a nonempty bounded set, `√` of a
-- nonnegative number), which old left to the statement using it.
/-- The values `2 * (1 - sin θ / θ)`, `θ ≠ 0`, lie in `[0, 4]` (`|sin θ| ≤ |θ|`). -/
theorem lower_bound_mem_Icc {θ : ℝ} (h : θ ≠ 0) : 2 * (1 - Real.sin θ / θ) ∈ Set.Icc 0 4 := by
  have : |Real.sin θ / θ| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 h)]
    exact Real.abs_sin_le_abs
  obtain ⟨h1, h2⟩ := abs_le.1 this
  constructor <;> linarith

/-- A known lower bound to the limit by Leech [Le56], which is $1.56\dots$. -/
@[well_defined by
  all_goals try first
    | exact ⟨_, 1, one_ne_zero, rfl⟩
    | exact ⟨4, by rintro _ ⟨θ, h, rfl⟩; exact (lower_bound_mem_Icc h).2⟩
    | exact le_csSup_of_le ⟨4, by rintro _ ⟨θ, h, rfl⟩; exact (lower_bound_mem_Icc h).2⟩
        ⟨1, one_ne_zero, rfl⟩ (lower_bound_mem_Icc one_ne_zero).1]
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})
/-- A known upper bound obtained by constructing Wichmann's Rulers [Wi63]. -/
@[well_defined]
noncomputable abbrev upper_bound := √3

/-- The existence of the limit has been proved by Erdős and Gál [ErGa48].
The lower bound has been proven by Leech [Le56], who refined an argument of Rédei and Rényi.
The upper bound is due to Wichmann [Wi63]. -/
@[category research solved, AMS 5]
lemma erdos170.existing_bounds :
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) := by sorry

#well_defined_obligations erdos170.existing_bounds
attribute [well_defined by all_goals try wd_eventually] erdos170.existing_bounds

end Erdos170
