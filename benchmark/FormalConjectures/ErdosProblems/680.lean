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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/680.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 680

*Reference:* [erdosproblems.com/680](https://www.erdosproblems.com/680)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/680.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos680

open Real

/--
Is it true that, for all sufficiently large $n$, there exists some $k$ such that
$$
p(n+k)>k^2+1,
$$
where $p(m)$ denotes the least prime factor of $m$?
-/
@[category research open, AMS 11]
theorem erdos_680.parts.i :
    answer(sorry) ↔ ∀ᶠ (n : ℕ) in .atTop, ∃ k ≠ 0, (n + k).minFac > k^2 + 1 := by
  sorry

#well_defined_obligations erdos_680.parts.i
attribute [well_defined by all_goals try wd_eventually] erdos_680.parts.i

/--
Can one prove this is false if we replace $k^2+1$ by $e^{(1+\epsilon)\sqrt{k}}+C_\epsilon$, for all
$\epsilon>0$, where $C_\epsilon>0$ is some constant?
-/
@[category research open, AMS 11]
theorem erdos_680.parts.ii : answer(sorry) ↔ ∀ ε > 0, ∃ C > 0,
    ¬ ∀ᶠ (n : ℕ) in Filter.atTop, ∃ k ≠ 0,
    Nat.minFac (n + k) > exp ((1 + ε) * √k) + C := by
  sorry

#well_defined_obligations erdos_680.parts.ii
attribute [well_defined by all_goals try wd_eventually] erdos_680.parts.ii

end Erdos680
