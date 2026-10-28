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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1065.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1065

*Reference:* [erdosproblems.com/1065](https://www.erdosproblems.com/1065)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1065.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos1065

/--
Are there infinitely many primes $p$ such that $p = 2^k * q + 1$
for some prime $q$ and $k ≥ 0$?

This is mentioned as B46
in [Unsolved Problems in Number Theory](https://doi.org/10.1007/978-0-387-26677-0)
by *Richard K. Guy*
 -/
@[category research open, AMS 11]
theorem erdos_1065.parts.i :
    answer(sorry) ↔ Set.Infinite {p | ∃ q k, p.Prime ∧ q.Prime ∧ p = 2^k * q + 1} := by
  sorry

#well_defined_obligations erdos_1065.parts.i
attribute [well_defined] erdos_1065.parts.i

/--
Are there infinitely many primes $p$ such that $p = 2^k 3^l q + 1$
for some prime $q$ and $k ≥ 0$, $l ≥ 0$?
-/
@[category research open, AMS 11]
theorem erdos_1065.parts.ii : answer(sorry) ↔
    Set.Infinite {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2^k * 3^l * q + 1} := by
  sorry

#well_defined_obligations erdos_1065.parts.ii
attribute [well_defined] erdos_1065.parts.ii

end Erdos1065
