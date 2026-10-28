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

-- port: ported from `Archive/benchmark/FormalConjectures/WrittenOnTheWallII/GraphConjecture103.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Written on the Wall II - Conjecture 103

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

/-! Mirrored from `FormalConjectures/WrittenOnTheWallII/GraphConjecture103.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/WrittenOnTheWallII/RESULTS.md` for the triage. -/

namespace WrittenOnTheWallII.GraphConjecture103

open SimpleGraph

/-- The 11-vertex counterexample: a triangle with four leaves on each of two vertices. -/
@[well_defined]
abbrev wowii103Counterexample : SimpleGraph (Fin 11) :=
  SimpleGraph.fromEdgeSet {
    s(0, 1), s(0, 2), s(1, 2),
    s(0, 3), s(0, 4), s(0, 5), s(0, 6),
    s(1, 7), s(1, 8), s(1, 9), s(1, 10)
  }

/-- The counterexample is connected. -/
@[category test, AMS 5]
theorem wowii103Counterexample_connected : wowii103Counterexample.Connected := by
  decide

/-- The counterexample has independence number nine. -/
@[category test, AMS 5]
theorem wowii103Counterexample_indepNum : wowii103Counterexample.indepNum = 9 := by
  sorry --this was previously proven using `native_decide`

/-- The largest induced bipartite subgraph of the counterexample has ten vertices. -/
@[category test, AMS 5]
theorem wowii103Counterexample_bipartiteSize :
    wowii103Counterexample.largestInducedBipartiteSubgraphSize = 10 := by
  sorry --this was previously proven using `native_decide`

/-- The counterexample has average eccentricity $30/11$. -/
@[category test, AMS 5]
theorem wowii103Counterexample_averageEccentricity :
    averageEccentricity wowii103Counterexample = 30 / 11 := by
  unfold averageEccentricity
  have hsum : (∑ v : Fin 11, (wowii103Counterexample.eccent v).toNat) = 30 := by
    simp_rw [eccent_eq_computable wowii103Counterexample wowii103Counterexample_connected]
    decide
  rw [hsum]
  norm_num

/-- The logarithm of the counterexample's average eccentricity lies strictly between one and two. -/
@[category test, AMS 5]
theorem one_lt_log_thirty_eleven_and_lt_two :
    1 < Real.log (30 / 11 : ℝ) ∧ Real.log (30 / 11 : ℝ) < 2 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  · exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans (by norm_num)

/--
WOWII [Conjecture 103](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

For a simple connected graph $G$,
$\alpha(G) \le \lfloor b(G) - \ln(\mathrm{ecc\_avg}(G)) \rfloor$
where $\alpha(G) = G.\mathrm{indepNum}$ is the independence number,
$b(G)$ is the largest induced bipartite subgraph size, and
$\mathrm{ecc\_avg}(G) = G.\mathrm{averageEccentricity}$ is the average
eccentricity of $G$. Uses `Real.log` (natural logarithm).

This conjecture is false. The graph `wowii103Counterexample` has independence number $9$,
largest induced bipartite subgraph size $10$, and average eccentricity $30/11$. Since
$1 < \ln(30/11) < 2$, the proposed upper bound is $8$.
-/
@[category research solved, AMS 5]
theorem conjecture103 : answer(False) ↔
    ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) (_h : G.Connected),
      (G.indepNum : ℝ) ≤ ⌊b G - Real.log (averageEccentricity G)⌋ := by
  show False ↔ _
  rw [false_iff]
  intro h
  have hbad := h (Fin 11) wowii103Counterexample wowii103Counterexample_connected
  rw [wowii103Counterexample_indepNum, b, wowii103Counterexample_bipartiteSize,
    wowii103Counterexample_averageEccentricity] at hbad
  have hfloor : ⌊(10 : ℝ) - Real.log (30 / 11 : ℝ)⌋ = (8 : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith [one_lt_log_thirty_eleven_and_lt_two.1,
      one_lt_log_thirty_eleven_and_lt_two.2]
  norm_num [hfloor] at hbad

#well_defined_obligations conjecture103
-- `0 < averageEccentricity G` (for `log`): every eccentricity of a connected nontrivial graph is
-- finite and nonzero.
attribute [well_defined by
  all_goals first
    | exact ⟨Fintype.card _, by rintro _ ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩
    | exact ⟨Fintype.card _, by rintro _ ⟨s, -, rfl⟩; exact s.card_le_univ⟩
    | (unfold averageEccentricity
       apply div_pos _ (by exact_mod_cast Fintype.card_pos)
       obtain ⟨v⟩ := ‹G.Connected›.nonempty
       have h1 := G.eccent_ne_zero v
       have h2 := ne_top_of_le_ne_top (connected_iff_ediam_ne_top.1 ‹_›)
         (G.eccent_le_ediam (u := v))
       have h3 := Finset.single_le_sum (f := fun v => (G.eccent v).toNat)
         (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
       exact_mod_cast (ENat.toNat_pos h1 h2).trans_le h3)
  ] conjecture103

end WrittenOnTheWallII.GraphConjecture103
