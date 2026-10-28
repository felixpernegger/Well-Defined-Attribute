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

-- port: ported from `Archive/benchmark/FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Independent Domination of Regular Graphs, Conjecture 1.6

*Reference:* [arxiv/2107.00295](https://arxiv.org/abs/2107.00295)
**On independent domination of regular graphs**
by *Eun-Kyung Cho, Ilkyoo Choi, Boram Park*

The conjecture was subsequently proved by Cho, Kim, Kim and Oum, as
Corollary 1.3 of:

*Reference:* [arxiv/2202.09594](https://arxiv.org/abs/2202.09594)
**Independent domination of graphs with bounded maximum degree**
by *Eun-Kyung Cho, Jinha Kim, Minki Kim, Sang-il Oum*,
J. Combin. Theory Ser. B 158 (2023), 341-352.

Corollary 1.3 states that every graph $G$ with maximum degree at most $\Delta$
and no isolated vertices has an independent dominating set of size at most
$\left(1 - \frac{\Delta}{\lfloor (\Delta+2)^2/4 \rfloor}\right)\lvert V(G)\rvert$.
Expanding the floor for even and odd $\Delta$ gives exactly the two
statements below.
-/

/-! Mirrored from `FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Arxiv/RESULTS.md` for the triage. -/

namespace Arxiv.«2107.00295»
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/--
**Conjecture 1.6 (Even case).**
For a nonempty isolate-free graph $G$ on $n$ vertices,
if $D$ is even, then $(D + 2)^2 \cdot i(G) \leq (D^2 + 4) \cdot n$.

Proved by Cho, Kim, Kim and Oum ([arxiv/2202.09594](https://arxiv.org/abs/2202.09594),
Corollary 1.3).
-/
@[category research solved, AMS 5]
theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2)^2 * i ≤ (D^2 + 4) * n := by
  sorry

-- junk, self-refuting: `G.minDegree` is `0` without vertices, which falsifies
-- `hIso : 0 < G.minDegree`.
-- (`indepDominationNumber` is well defined: a maximal independent set dominates.)
#well_defined_obligations independentDominationEven
attribute [well_defined by
  all_goals try (
    classical
    obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun s : Finset V => G.IsIndepSet (s : Set V)) Finset.card ⟨∅, by simp⟩
    refine ⟨D, (Finset.mem_filter.1 hD).2, fun v => ?_⟩
    by_contra h
    push Not at h
    have hind : G.IsIndepSet ((insert v D : Finset V) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
      exact ⟨(Finset.mem_filter.1 hD).2, fun w hw _ => ⟨h.2 w hw, fun hwv => h.2 w hw hwv.symm⟩⟩
    have := hmax (insert v D) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hind⟩)
    rw [Finset.card_insert_of_notMem (by simpa using h.1)] at this
    omega)
  ] independentDominationEven

/--
**Conjecture 1.6 (Odd case).**
For a nonempty isolate-free graph $G$ on $n$ vertices,
if $D$ is odd, then $(D + 1)(D + 3) \cdot i(G) \leq (D^2 + 3) \cdot n$.

Proved by Cho, Kim, Kim and Oum ([arxiv/2202.09594](https://arxiv.org/abs/2202.09594),
Corollary 1.3).
-/
@[category research solved, AMS 5]
theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D^2 + 3) * n := by
  sorry

-- junk, self-refuting: `G.minDegree` is `0` without vertices, which falsifies
-- `hIso : 0 < G.minDegree`.
-- (`indepDominationNumber` is well defined: a maximal independent set dominates.)
#well_defined_obligations independentDominationOdd
attribute [well_defined by
  all_goals try (
    classical
    obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun s : Finset V => G.IsIndepSet (s : Set V)) Finset.card ⟨∅, by simp⟩
    refine ⟨D, (Finset.mem_filter.1 hD).2, fun v => ?_⟩
    by_contra h
    push Not at h
    have hind : G.IsIndepSet ((insert v D : Finset V) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
      exact ⟨(Finset.mem_filter.1 hD).2, fun w hw _ => ⟨h.2 w hw, fun hwv => h.2 w hw hwv.symm⟩⟩
    have := hmax (insert v D) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hind⟩)
    rw [Finset.card_insert_of_notMem (by simpa using h.1)] at this
    omega)
  ] independentDominationOdd

end Arxiv.«2107.00295»
