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
import WellDefinedBenchmarkNew

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/568.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 568

*References:*
- [erdosproblems.com/568](https://www.erdosproblems.com/568)
- [EFRS93] Erdős, P. and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Ramsey size linear
  graphs. Combin. Probab. Comput. (1993), 389-399.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/568.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos568

/--
Let $G$ be a graph such that $R(G,T_n)\ll n$ for any tree $T_n$ on $n$ vertices and
$R(G,K_n)\ll n^2$. Is it true that, for any $H$ with $m$ edges and no isolated vertices,
$$R(G,H)\ll m?$$

In other words, is $G$ Ramsey size linear?

This problem is #33 in Ramsey Theory in the graphs problem collection.
-/
@[category research open, AMS 5]
theorem erdos_568 : answer(sorry) ↔
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∃ c₁ > (0 : ℝ), ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
        T.IsTree → (SimpleGraph.graphRamsey G T : ℝ) ≤ c₁ * n) →
      (∃ c₂ > (0 : ℝ), ∀ (n : ℕ),
        (SimpleGraph.graphRamsey G (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ c₂ * (n : ℝ) ^ 2) →
      G.IsRamseySizeLinear := by
  sorry

#well_defined_obligations erdos_568
attribute [well_defined] erdos_568

end Erdos568
