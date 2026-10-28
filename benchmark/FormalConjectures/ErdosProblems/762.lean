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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/762.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 762

*References:*
- [erdosproblems.com/762](https://www.erdosproblems.com/762)
- [EGS90] Erdős, Paul and Gimbel, John and Straight, H. Joseph, *Chromatic number versus
  cochromatic number in graphs with bounded clique number*. European J. Combin. (1990), 235-240.
- [St24b] R. Steiner, *On the difference between the chromatic and cochromatic number*.
  arXiv:2408.02400 (2024).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/762.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos762

/--
The cochromatic number of $G$, denoted by $\zeta(G)$, is the minimum number of colours needed to
colour the vertices of $G$ such that each colour class induces either a complete graph or empty
graph.

Is it true that if $G$ has no $K_5$ and $\zeta(G)\geq 4$ then $\chi(G) \leq \zeta(G)+2$?

This has been disproved by Steiner [St24b], who constructed a graph $G$ with $\omega(G)=4$,
$\zeta(G)=4$, and $\chi(G)=7$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos762.lean"]
theorem erdos_762 : answer(False) ↔
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree 5 → 4 ≤ G.cochromaticNumber →
        G.chromaticNumber ≤ G.cochromaticNumber + 2 := by
  sorry

#well_defined_obligations erdos_762
attribute [well_defined] erdos_762

/--
A conjecture of Erdős, Gimbel, and Straight [EGS90], who proved that for every $n>2$ there exists
some $f(n)$ such that if $G$ contains no clique on $n$ vertices then $\chi(G)\leq \zeta(G)+f(n)$.
-/
@[category research solved, AMS 5]
theorem erdos_762.variants.bounded_clique_number (n : ℕ) (hn : 2 < n) :
    ∃ f : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree n → G.chromaticNumber ≤ G.cochromaticNumber + f := by
  sorry

#well_defined_obligations erdos_762.variants.bounded_clique_number
attribute [well_defined] erdos_762.variants.bounded_clique_number

/--
This has been disproved by Steiner [St24b], who constructed a graph $G$ with $\omega(G)=4$,
$\zeta(G)=4$, and $\chi(G)=7$.
-/
@[category research solved, AMS 5]
theorem erdos_762.variants.steiner :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = 4 ∧ G.cochromaticNumber = 4 ∧ G.chromaticNumber = 7 := by
  sorry

#well_defined_obligations erdos_762.variants.steiner
attribute [well_defined by
  all_goals wd_erdos
  ] erdos_762.variants.steiner

end Erdos762
