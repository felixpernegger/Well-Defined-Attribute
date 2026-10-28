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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/298.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 298

*References:*
- [erdosproblems.com/298](https://www.erdosproblems.com/298)
- [Bl21] Bloom, T. F., On a density conjecture about unit fractions. arXiv:2112.03726 (2021).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/298.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos298

/--
Does every set $A \subseteq \mathbb{N}$ of positive density contain some finite $S \subset A$ such that
$\sum_{n \in S} \frac{1}{n} = 1$?

The answer is yes, proved by Bloom [Bl21] (even if 'positive density' is interpreted as 'positive
upper density', which is likely what Erdős intended).

The theorem below uses the positive-upper-density interpretation; the literal natural-density
interpretation is recorded separately.

This was formalized in Lean 3 by Bloom and Mehta.
-/
@[category research solved, AMS 11, formal_proof using other_system at "https://github.com/b-mehta/unit-fractions/blob/master/src/final_results.lean"]
theorem erdos_298 : answer(True) ↔ (∀ (A : Set ℕ), 0 ∉ A → 0 < A.upperDensity →
    ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1) := by
  sorry

#well_defined_obligations erdos_298
attribute [well_defined by all_goals try wd_eventually] erdos_298

/--
The literal natural-density interpretation of Erdős Problem 298 follows from [Bl21].
-/
@[category research solved, AMS 11]
theorem erdos_298.variants.natural_density : answer(True) ↔ (∀ (A : Set ℕ), 0 ∉ A →
    A.HasPosDensity →
    ∃ (S : Finset ℕ), ↑S ⊆ A ∧ ∑ n ∈ S, (1 / n : ℚ) = 1) := by
  sorry

#well_defined_obligations erdos_298.variants.natural_density
attribute [well_defined] erdos_298.variants.natural_density

end Erdos298
