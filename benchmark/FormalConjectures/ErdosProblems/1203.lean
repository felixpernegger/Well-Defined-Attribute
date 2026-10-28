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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1203.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1203

*References:*
- [erdosproblems.com/1203](https://www.erdosproblems.com/1203)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1203.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Real
open scoped ArithmeticFunction.omega

namespace Erdos1203

/--
If $\omega(n)$ counts the number of distinct prime divisors of $n$ then let
$F(n)=\max_k \omega(n+k)\frac{\log\log k}{\log k}.$
-/
-- junk, benign: `log k` and `log (log k)` at `k = 0, 1` inside `⨆ k`: the terms are junk `0` there,
-- while (for `n ≥ 1`, which the condition `n + k ≠ 0` requires) some `k ≥ 3` with `n + k` prime
-- gives a positive term, so the supremum is unchanged (old: the statements using `F` are
-- asymptotic and untriaged).
@[well_defined if [∀ (k : ℕ), n + k ≠ (0 : ℕ),
    BddAbove (α := ℝ) (Set.range fun (k : ℕ) ↦ (↑((ω : ℕ → ℕ) (n + k)) : ℝ) * (log (log (↑k : ℝ)) / log (↑k : ℝ)))]
  by all_goals try wd_conds]
noncomputable def F (n : ℕ) : ℝ :=
  ⨆ k : ℕ, (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))

/--
Prove that $F(n)\to \infty$ as $n\to \infty$.
-/
@[category research open, AMS 11]
theorem erdos_1203 :
    answer(sorry) ↔ Tendsto F atTop atTop := by
  sorry

#well_defined_obligations erdos_1203
attribute [well_defined by all_goals try wd_eventually] erdos_1203

/--
It is easy to prove that $F(n)\geq 1-o(1)$.
-/
@[category research solved, AMS 11]
theorem erdos_1203.variants.lower_bound :
    ∀ ε > 0, ∀ᶠ n in atTop, F n ≥ 1 - ε := by
  sorry

#well_defined_obligations erdos_1203.variants.lower_bound
attribute [well_defined by all_goals try wd_eventually] erdos_1203.variants.lower_bound

end Erdos1203
