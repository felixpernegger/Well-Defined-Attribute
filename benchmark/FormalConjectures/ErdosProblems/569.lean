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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/569.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 569

*References:*
- [erdosproblems.com/569](https://www.erdosproblems.com/569)
- [EFRS93] Erdős, Paul and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Ramsey size linear
  graphs. Combin. Probab. Comput. (1993), 389-399.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/569.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos569

/--
Let $k\geq 1$. What is the best possible $c_k$ such that
$$R(C_{2k+1},H)\leq c_k m$$
for any graph $H$ on $m$ edges without isolated vertices?

This problem is #34 in Ramsey Theory in the graphs problem collection.
-/
@[category research open, AMS 5]
theorem erdos_569 :
    let c : ℕ → ℝ := answer(sorry)
    ∀ (k : ℕ) (hk : 1 ≤ k),
      sInf {C : ℝ | 0 < C ∧
        ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          (∀ v, 0 < H.degree v) →
          H.edgeSet.ncard = m →
          (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m} =
            c k := by
  sorry

-- junk, benign: `sInf ∅ = 0`, but the set is nonempty by the known linear bound for odd cycles
-- (the answer `c k` presupposes it); it is bounded below by `0`.
#well_defined_obligations erdos_569
attribute [well_defined] erdos_569

end Erdos569
