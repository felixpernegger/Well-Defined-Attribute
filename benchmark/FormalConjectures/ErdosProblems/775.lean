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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/775.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 775

*References:*
- [erdosproblems.com/775](https://www.erdosproblems.com/775)
- [Ga25] Gao, J., *On cliques in hypergraphs*. arXiv:2510.14804 (2025).
- [MoMo65] Moon, J. W. and Moser, L., *On cliques in graphs*. Israel J. Math. (1965), 23-28.
- [Sp71] Spencer, J. H., *On cliques in graphs*. Israel J. Math. (1971), 419-421.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/775.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter

namespace Erdos775

/--
Is there a $3$-uniform hypergraph on $n$ vertices which contains at least $n-O(1)$ different
sizes of cliques (maximal complete subgraphs)?

The answer is no, as proved by Gao [Ga25]: more generally, for any $k\geq 3$, every $k$-uniform
hypergraph on $n$ vertices contains at most $n-f_k(n)$ different sizes of cliques, where
$f_k(n)\to \infty$ as $n\to \infty$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos775.lean"]
theorem erdos_775 : answer(False) ↔
    ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, ∃ H : ThreeUniformHypergraph (Fin n),
      n - C ≤ (ThreeUniformHypergraph.cliqueSizes H).ncard := by
  sorry

#well_defined_obligations erdos_775
attribute [well_defined by all_goals try wd_eventually] erdos_775

/--
The answer is no, as proved by Gao [Ga25]: more generally, for any $k\geq 3$, every $k$-uniform
hypergraph on $n$ vertices contains at most $n-f_k(n)$ different sizes of cliques, where
$f_k(n)\to \infty$ as $n\to \infty$.
-/
@[category research solved, AMS 5]
theorem erdos_775.variants.gao :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : ThreeUniformHypergraph (Fin n),
        (ThreeUniformHypergraph.cliqueSizes H).ncard + f n ≤ n := by
  sorry

#well_defined_obligations erdos_775.variants.gao
attribute [well_defined by all_goals try wd_eventually] erdos_775.variants.gao

/--
For graphs, Spencer [Sp71] constructed a graph which contains cliques of at least
$n-\log_2n+O(1)$ different sizes.
-/
@[category research solved, AMS 5]
theorem erdos_775.variants.spencer :
    ∃ C : ℝ, ∀ n : ℕ, ∃ G : SimpleGraph (Fin n),
      (n : ℝ) - Real.logb 2 (n : ℝ) - C ≤ ((SimpleGraph.cliqueSizes G).ncard : ℝ) := by
  sorry

-- junk, benign: `logb 2 n` is junk only at `n = 0` (`logb 2 0 = 0`), one value absorbed by the
-- constant `C`. `G.cliqueSizes` is finite (proved: clique sizes are at most `n`).
#well_defined_obligations erdos_775.variants.spencer
attribute [well_defined by
  all_goals try exact (Set.finite_Iic n).subset (by
    rintro _ ⟨S, -, rfl⟩; simpa using S.card_le_univ)
  ] erdos_775.variants.spencer

/--
For graphs, Spencer [Sp71] constructed a graph which contains cliques of at least
$n-\log_2n+O(1)$ different sizes, which Moon and Moser [MoMo65] showed to be best possible.
-/
@[category research solved, AMS 5]
theorem erdos_775.variants.moon_moser :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ((SimpleGraph.cliqueSizes G).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C := by
  sorry

-- junk, benign: `logb 2 n` is junk only at `n = 0` (`logb 2 0 = 0`), one value absorbed by the
-- constant `C`. `G.cliqueSizes` is finite (proved: clique sizes are at most `n`).
#well_defined_obligations erdos_775.variants.moon_moser
attribute [well_defined by
  all_goals try exact (Set.finite_Iic n).subset (by
    rintro _ ⟨S, -, rfl⟩; simpa using S.card_le_univ)
  ] erdos_775.variants.moon_moser

end Erdos775
