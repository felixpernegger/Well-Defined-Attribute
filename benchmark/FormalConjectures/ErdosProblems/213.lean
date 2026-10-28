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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/213.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 213

*Reference:* [erdosproblems.com/213](https://www.erdosproblems.com/213)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/213.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open EuclideanGeometry

namespace Erdos213

/--
The predicate (on $n$) that there exist $n$ points in $\mathbb{R}^2$,
no three on a line and no four on a circle,
such that all pairwise distances are integers.
-/
@[well_defined if [∀ (S : Set (ℝ^(2 : ℕ))), S.Finite → S.ncard = n → NonTrilinear S → ∀ Q ⊆ S, Q.Finite]
  by all_goals try wd_conds]
def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
@[category research open, AMS 52]
theorem erdos_213 : answer(sorry) ↔ ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

#well_defined_obligations erdos_213
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  exact ‹Set.Finite _›.subset ‹_›
  ] erdos_213

/--
The best construction to date, due to Kreisel and Kurz, has $n = 7$.
-/
@[category research solved, AMS 52]
theorem erdos_213.variants.KK08 : Erdos213For 7 := by sorry

#well_defined_obligations erdos_213.variants.KK08
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  exact ‹Set.Finite _›.subset ‹_›
  ] erdos_213.variants.KK08

end Erdos213
