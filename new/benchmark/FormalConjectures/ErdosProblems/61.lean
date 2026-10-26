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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/61.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 61 -- Erdős–Hajnal Conjecture

*Reference:* [erdosproblems.com/61](https://www.erdosproblems.com/61)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/61.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter
open SimpleGraph
open Real

namespace Erdos61

/-
For a graph $H$, consider all graphs $G$ that do not contain $H$ as an induced subgraph.
We would like to find a lower bound $f(n)$ such that every such $G$ on $n$ vertices
has a clique or independent set of size $\ge f(n)$ for sufficiently large $n$.
-/
@[well_defined if [∀ (n : ℕ) (G : SimpleGraph (Fin n)), (¬∃ (g : α ↪ Fin n), H = SimpleGraph.comap (⇑g : α → Fin n) G) → BddAbove (α := ℕ) {n_1 : ℕ | ∃ (s : Finset (Fin n)), G.IsNIndepSet n_1 s},
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (¬∃ (g : α ↪ Fin n), H = SimpleGraph.comap (⇑g : α → Fin n) G) → ¬(↑α(G) : ℝ) ≥ f n → BddAbove (α := ℕ) {n_1 : ℕ | ∃ (s : Finset (Fin n)), G.IsNClique n_1 s}]
  by all_goals try wd_conds]
def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/--
The Erdős–Hajnal Conjecture states that there is a constant $c(H) > 0$ for each
$H$ such that we can take $f(n) = n^{c(H)}$ in the above formulation.
-/
@[category research open, AMS 5]
theorem erdos_61 :
    answer(sorry) ↔ ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) := by
  sorry

#well_defined_obligations erdos_61
attribute [well_defined by
  -- Clique and independence numbers of graphs on `Fin n` are bounded by `n`.
  exact ⟨fun _ _ _ => ⟨Fintype.card _, by rintro _ ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩,
    fun _ _ _ _ => ⟨Fintype.card _, by rintro _ ⟨s, hs⟩; exact hs.card_eq ▸ s.card_le_univ⟩⟩
  ] erdos_61

/--
Erdős and Hajnal [ErHa89] proved that we can take $f(n) = \exp(c_H \sqrt{\log n})$
for some constant $c_H > 0$ depending on $H$.

[ErHa89] Erdős, P. and Hajnal, A., Ramsey-type theorems. Discrete Appl. Math. (1989), 37-52.
-/
@[category research solved, AMS 5]
theorem erdos_61.variants.erha89 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => exp (c * sqrt (log n))) := by
  sorry

-- junk, benign: `log 0` (needs `0 < n`) only at `n = 0`, while `IsErdosHajnalLowerBound` only
-- uses `f n` for `n` large (`∀ᶠ n in atTop`).
#well_defined_obligations erdos_61.variants.erha89
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_61.variants.erha89

/--
Bucić, Nguyen, Scott, and Seymour [BNSS23] improved this to
$f(n) = \exp(c_H \sqrt{\log n \log \log n})$ for some constant $c_H > 0$ depending on $H$.

[BNSS23] Bucić, M. and Nguyen, T. and Scott, A. and Seymour, P., A loglog step towards Erdos-Hajnal
-/
@[category research solved, AMS 5]
theorem erdos_61.variants.bnss23 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => exp (c * sqrt (log n * log (log n)))) := by
  sorry

-- junk, benign: `log 0`, `log (log 1)` and `√` of `log 2 * log (log 2) < 0` only at
-- `n = 0, 1, 2`, while `IsErdosHajnalLowerBound` only uses `f n` for `n` large (`∀ᶠ n in atTop`).
#well_defined_obligations erdos_61.variants.bnss23
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_61.variants.bnss23

/--
Nguyen, Scott, and Seymour [NSS23] proved the conjecture for $H = P_5$, the path on five
vertices: every $P_5$-free graph on $n$ vertices has a clique or independent set of
polynomial size.

[NSS23] Nguyen, T., Scott, A. and Seymour, P., Induced subgraph density. VII. The
five-vertex path. [arXiv:2312.15333](https://arxiv.org/abs/2312.15333)
-/
@[category research solved, AMS 5]
theorem erdos_61.variants.p5 :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound (pathGraph 5) (fun n : ℕ => (n : ℝ) ^ c) := by
  sorry

#well_defined_obligations erdos_61.variants.p5
attribute [well_defined by
  all_goals wd_split
  all_goals first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_61.variants.p5

/--
Chudnovsky, Scott, Seymour, and Spirkl [CSSS23] proved the conjecture for $H = C_5$, the
cycle on five vertices: every graph with no induced five-cycle has a clique or independent
set of polynomial size.

[CSSS23] Chudnovsky, M., Scott, A., Seymour, P. and Spirkl, S., Erdős–Hajnal for graphs with
no 5-hole. Proc. Lond. Math. Soc. (3) 126 (2023), 997–1014.
-/
@[category research solved, AMS 5]
theorem erdos_61.variants.c5 :
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound (cycleGraph 5) (fun n : ℕ => (n : ℝ) ^ c) := by
  sorry

#well_defined_obligations erdos_61.variants.c5
attribute [well_defined by
  all_goals wd_split
  all_goals first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_61.variants.c5

end Erdos61
