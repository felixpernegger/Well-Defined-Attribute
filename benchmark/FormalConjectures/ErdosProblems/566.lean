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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/566.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 566

*References*:
- [erdosproblems.com/566](https://www.erdosproblems.com/566)
- [EFRS93] Erdős, Faudree, Rousseau and Schelp, _Ramsey size linear graphs_.
Combin. Probab. Comput. (1993), 389-399.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/566.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos566

open SimpleGraph

/--
Let $G$ be such that any subgraph on $k$ vertices has at most $2k-3$ edges.
Is it true that, if $H$ has $m$ edges and no isolated vertices, then $R(G,H) \ll m$?

In other words: if $G$ is sparse (every induced subgraph on $k$ vertices has $≤ 2k-3$ edges),
is $G$ Ramsey size linear?
-/
@[category research open, AMS 5]
theorem erdos_566 : answer(sorry) ↔
    ∀ (p : ℕ) (G : SimpleGraph (Fin p)),
      (∀ S : Finset (Fin p), 2 ≤ S.card → (G.induce S).edgeSet.ncard ≤ 2 * S.card - 3) →
      G.IsRamseySizeLinear := by
  sorry

#well_defined_obligations erdos_566
attribute [well_defined by
  all_goals wd_lt_tactics
  ] erdos_566

end Erdos566
