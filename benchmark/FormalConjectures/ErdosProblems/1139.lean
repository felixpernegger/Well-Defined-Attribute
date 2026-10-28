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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1139.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# Erdős Problem 1139

*Reference:* [erdosproblems.com/1139](https://www.erdosproblems.com/1139)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1139.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Filter
open scoped ArithmeticFunction.Omega
open scoped Topology

namespace Erdos1139

/--
Let $1\leq u_1 < u_2 < \cdots$ be the sequence of integers with at most $2$ prime factors.
Is it true that $$\limsup_{k \to \infty} \frac{u_{k+1}-u_k}{\log k}=\infty?$$
-/
@[category research open, AMS 11]
theorem erdos_1139 :
    answer(sorry) ↔
      letI u := Nat.nth (fun n ↦ 0 < n ∧ Ω n ≤ 2)
      atTop.limsup (fun k : ℕ ↦ (((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : EReal)) = ⊤ := by
  sorry

-- junk, benign: `log (0 + 1) = 0` makes the `k = 0` term junk, one term of a `limsup`. The other
-- conditions hold: `{n | 0 < n ∧ Ω n ≤ 2}` contains the primes, so `nth` is defined, and the
-- differences of real numbers in `EReal` are never `⊤`, `⊥`.
#well_defined_obligations erdos_1139
attribute [well_defined by all_goals try wd_eventually] erdos_1139

end Erdos1139
