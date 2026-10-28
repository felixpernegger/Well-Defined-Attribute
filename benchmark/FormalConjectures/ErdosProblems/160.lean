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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/160.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 160

*Reference:* [erdosproblems.com/160](https://www.erdosproblems.com/160)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/160.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos160

/--
Let $h(n)$ be the smallest $k$ such that $\{1,\ldots,n\}$ can be coloured with $k$ colours
so that every four-term arithmetic progression must contain at least three distinct colours.
-/
@[well_defined if [∀ (k : ℕ) (colouring : ↥(Finset.Icc (1 : ℕ) n) → Fin k) (progression : Set ℕ), progression ⊆ (↑(Finset.Icc (1 : ℕ) n) : Set ℕ) ∧ progression.IsAPOfLength (4 : ℕ∞) → (colouring '' {k : ↥(Finset.Icc (1 : ℕ) n) | (↑k : ℕ) ∈ progression}).Finite,
    Set.Nonempty (α := ℕ) {k : ℕ | ∃ (colouring : ↥(Finset.Icc (1 : ℕ) n) → Fin k), ∀ (progression : Set ℕ), progression ⊆ (↑(Finset.Icc (1 : ℕ) n) : Set ℕ) ∧ progression.IsAPOfLength (4 : ℕ∞) → (3 : ℕ) ≤ (colouring '' {k : ↥(Finset.Icc (1 : ℕ) n) | (↑k : ℕ) ∈ progression}).ncard},
    BddBelow (α := ℕ) {k : ℕ | ∃ (colouring : ↥(Finset.Icc (1 : ℕ) n) → Fin k), ∀ (progression : Set ℕ), progression ⊆ (↑(Finset.Icc (1 : ℕ) n) : Set ℕ) ∧ progression.IsAPOfLength (4 : ℕ∞) → (3 : ℕ) ≤ (colouring '' {k : ↥(Finset.Icc (1 : ℕ) n) | (↑k : ℕ) ∈ progression}).ncard}]
  by all_goals try wd_conds]
noncomputable def erdos_160.h (n : ℕ) : ℕ :=
    sInf {k | ∃ (colouring : Finset.Icc 1 n → Fin k), ∀ (progression : Set ℕ),
    (progression ⊆ Finset.Icc 1 n ∧ progression.IsAPOfLength 4) →
    3 ≤ (colouring '' {k | (k : ℕ) ∈ progression}).ncard}


open Filter

/--
On [Mathoverflow](https://mathoverflow.net/a/410815) user
[leechlattice](https://mathoverflow.net/users/125498/leechlattice) shows that
$h(n) \ll n^{\frac 2 3}$.
-/
@[category research solved, AMS 5 51]
theorem erdos_160.known_upper :
    (fun n => (erdos_160.h n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

#well_defined_obligations erdos_160.known_upper
attribute [well_defined by all_goals try wd_eventually] erdos_160.known_upper

open Real

/--
Estimate $h(n)$ by finding a better upper bound.
-/
@[category research open, AMS 5 51]
theorem erdos_160.better_upper :
    let upper_bound : ℕ → ℝ := answer(sorry)
    (fun n => (erdos_160.h n : ℝ)) =O[atTop] upper_bound ∧
    upper_bound =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

#well_defined_obligations erdos_160.better_upper
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  -- sorry: an injective colouring (`k = n` colours) gives every 4-term AP 4 distinct colours.
  all_goals sorry
  ] erdos_160.better_upper

/--
Estimate $h(n)$ by finding a better lower bound.
-/
@[category research open, AMS 5 51]
theorem erdos_160.better_lower:
    let lower_bound : ℕ → ℝ := answer(sorry)
    (lower_bound =O[atTop] fun n => (erdos_160.h n : ℝ)) ∧
    ∀ c > 0,
    (fun (n : ℕ) => exp (c * log n ^ ((1 : ℝ) / 12))) =O[atTop] (fun n => (erdos_160.h n : ℝ)) →
    ∀ c > 0, (fun (n : ℕ) => exp (c * log n ^ ((1 : ℝ) / 12))) =o[atTop] lower_bound := by
  sorry

#well_defined_obligations erdos_160.better_lower
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  -- sorry: an injective colouring (`k = n` colours) gives every 4-term AP 4 distinct colours.
  all_goals try (show Set.Nonempty _; sorry)
  ] erdos_160.better_lower

/--
The observation of Zachary Hunter in [that question](https://mathoverflow.net/q/410808)
coupled with the bounds of Kelley-Meka [KeMe23](https://arxiv.org/abs/2302.05537) imply that
$$h(N) \gg \exp(c(\log N)^{\frac 1 {12}})$$
for some $c > 0$.
-/
@[category research solved, AMS 5 51]
theorem erdos_160.variants.known_lower :
    ∃ c > 0, (fun (n : ℕ) => exp (c * log (n : ℝ) ^ ((1 : ℝ) / 12)))
    =O[atTop] fun n => (erdos_160.h n : ℝ):= by
  sorry

#well_defined_obligations erdos_160.variants.known_lower
attribute [well_defined by all_goals try wd_eventually] erdos_160.variants.known_lower

end Erdos160
