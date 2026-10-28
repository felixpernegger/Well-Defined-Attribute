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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1072.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1072

*Reference:* [erdosproblems.com/1072](https://www.erdosproblems.com/1072)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1072.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Filter Finset Set
open scoped Topology

namespace Erdos1072

/-- For any prime $p$, let $f(p)$ be the least integer such that $f(p)! + 1 \equiv 0 \mod p$. -/
@[well_defined if [Set.Nonempty (α := ℕ) {n : ℕ | n ! + (1 : ℕ) ≡ (0 : ℕ) [MOD p]},
    BddBelow (α := ℕ) {n : ℕ | n ! + (1 : ℕ) ≡ (0 : ℕ) [MOD p]}]
  by all_goals try wd_conds]
noncomputable def f (p : ℕ) : ℕ := sInf {n | (n)! + 1 ≡ 0 [MOD p]}

/-- Is it true that there are infinitely many $p$ for which $f(p) = p − 1$? -/
@[category research open, AMS 11]
theorem erdos_1072.parts.i : answer(sorry) ↔ Set.Infinite {p | p.Prime ∧ f p = p - 1} := by
  sorry

#well_defined_obligations erdos_1072.parts.i
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  haveI := Fact.mk ‹Nat.Prime p›
  refine ⟨p - 1, ?_⟩
  rw [Set.mem_setOf_eq, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.wilsons_lemma]
  simp
  ] erdos_1072.parts.i

/-- Is it true that $f(p)/p \to 0$ for $p \to \infty$ in a density 1 subset of the primes? -/
@[category research open, AMS 11]
theorem erdos_1072.parts.ii :
    answer(sorry) ↔ ∃ (P : Set ℕ), P ⊆ {p | p.Prime} ∧ P.HasDensity 1 {p | p.Prime} ∧
      Tendsto (fun p => (f p / p : ℝ)) (atTop ⊓ principal P) (𝓝 0) := by
  sorry

#well_defined_obligations erdos_1072.parts.ii
attribute [well_defined by all_goals try wd_eventually] erdos_1072.parts.ii
/--
Erdős, Hardy, and Subbarao [HaSu02], believed that the number of $p \le x$ for which $f(p)=p−1$
is $o(x/\log x)$.

[HaSu02] Hardy, G. E. and Subbarao, M. V., _A modified problem of Pillai and some related questions._
Amer. Math. Monthly (2002), 554--559.
-/
@[category research open, AMS 11]
theorem erdos_1072.variants.littleo :
    (fun x ↦ (({p | p.Prime ∧ f p = p - 1} ∩ Icc 0 x).ncard : ℝ)) =o[atTop]
      (fun x ↦ x / Real.log x) := by
  sorry

#well_defined_obligations erdos_1072.variants.littleo
attribute [well_defined by all_goals try wd_eventually] erdos_1072.variants.littleo

end Erdos1072
