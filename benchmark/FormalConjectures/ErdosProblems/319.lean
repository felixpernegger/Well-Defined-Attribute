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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/319.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 319

*Reference:* [erdosproblems.com/319](https://www.erdosproblems.com/319)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/319.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter

open scoped Topology Finset Real

namespace Erdos319

/-- What is the size of the largest $A\subseteq\{1, \dots, N\}$ such that there is a function
$\delta : A \to \{-1, 1\}$ such that
$$
  \sum_{n\in A} \frac{\delta n}{n} = 0
$$
and
$$
  \sum_{n\in A'}\frac{\delta n}{n} \neq 0
$$
for all non-empty $A'\subsetneq A$. -/
@[category research open, AMS 5]
theorem erdos_319 (N : ℕ) : IsGreatest
    { #A | (A) (_ : A ⊆ Finset.Icc 1 N)
      (_ : ∃ δ : ℕ → ℤˣ, ∑ n ∈ A, (δ n : ℚ) / n = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → ∑ n ∈ A', (δ n : ℚ) / n ≠ 0) }
    answer(sorry) := by
  sorry

#well_defined_obligations erdos_319
attribute [well_defined by
  all_goals
    intro x hx h0
    have h0' : x = 0 := by exact_mod_cast h0
    subst h0'
    first
      | exact absurd (Finset.mem_Icc.1 (‹_ ⊆ Finset.Icc (1 : ℕ) N› hx)).1 (by omega)
      | exact absurd (Finset.mem_Icc.1
          (‹_ ⊆ Finset.Icc (1 : ℕ) N› ((Finset.ssubset_iff_subset_ne.1 ‹A' ⊂ A›).1 hx))).1 (by omega)
  ] erdos_319

-- Formalisation note: it's possible that solution to `erdos_319` needs to be
-- expressed asymptotically. To handle this we include an `IsTheta` variant below.
/-- Let $c(N)$ be the size of the largest $A\subseteq\{1, \dots, N\}$ such that there is a function
$\delta : A \to \{-1, 1\}$ such that
$$
  \sum_{n\in A} \frac{\delta n}{n} = 0
$$
and
$$
  \sum_{n\in A'}\frac{\delta n}{n} \neq 0
$$
for all non-empty $A'\subsetneq A$. What is $\Theta(c(N))$?-/
@[category research open, AMS 5]
theorem erdos_319.variants.isTheta (N : ℕ) (c : ℕ → ℝ)
    (h : ∀ N, IsGreatest
    { (#A : ℝ) | (A) (_ : A ⊆ Finset.Icc 1 N)
      (_ : ∃ δ : ℕ → ℤˣ, ∑ n ∈ A, (δ n : ℚ) / n = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → ∑ n ∈ A', (δ n : ℚ) / n ≠ 0) } (c N)) :
    c =Θ[atTop] (answer(sorry) : ℕ → ℝ) := by
  sorry

#well_defined_obligations erdos_319.variants.isTheta
attribute [well_defined] erdos_319.variants.isTheta

/-- Adenwalla has observed that a lower bound (on the maximum size of $A$) of
$$
  |A| \geq (1 - \frac{1}{e} + o(1))N
$$
follows from the main result of Croot [Cr01].

[Cr01] Croot, III, Ernest S., _On unit fractions with denominators in short intervals_.
Acta Arith. (2001), 99-114.
-/
@[category research solved, AMS 5]
theorem erdos_319.variants.lb : ∃ (o : ℕ → ℝ), (o =o[atTop] (1 : ℕ → ℝ)) ∧
    ∀ᶠ N in atTop, (1 - 1 / rexp 1 + o N) * N ≤ sSup { (#A : ℝ) | (A) (_ : A ⊆ Finset.Icc 1 N)
      (_ : ∃ δ : ℕ → ℤˣ, ∑ n ∈ A, (δ n : ℚ) / n = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → ∑ n ∈ A', (δ n : ℚ) / n ≠ 0) } := by
  sorry

#well_defined_obligations erdos_319.variants.lb
attribute [well_defined by all_goals try wd_eventually] erdos_319.variants.lb

end Erdos319
