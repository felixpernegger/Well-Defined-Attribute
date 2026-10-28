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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/389.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 389

*Reference:* [erdosproblems.com/389](https://www.erdosproblems.com/389)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/389.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos389

/--
Is it true that for every $n \geq 1$ there is a $k$ such that
$$
  n(n + 1) \cdots (n + k - 1) \mid (n + k) \cdots (n + 2k - 1)?
$$
-/
@[category research open, AMS 11]
theorem erdos_389 : answer(sorry) ↔
    ∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) := by
  sorry

#well_defined_obligations erdos_389
attribute [well_defined] erdos_389

/--
Bhavik Mehta has computed the minimal such $k$ for $1 \leq n \leq 18$.
For example, the minimal $k$ for $n = 4$ is $207$.
-/
@[category textbook, AMS 11]
theorem erdos_389.variants.mehta_four :
    IsLeast
      { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (4 + i) ∣ ∏ i ∈ Finset.range k, (4 + k + i) }
      207 := by
  refine ⟨⟨by norm_num, by native_decide⟩, ?_⟩
  intro k ⟨_, hdvd⟩
  by_contra! hlt
  interval_cases k <;> revert hdvd <;> native_decide

#well_defined_obligations erdos_389.variants.mehta_four
attribute [well_defined] erdos_389.variants.mehta_four

end Erdos389
