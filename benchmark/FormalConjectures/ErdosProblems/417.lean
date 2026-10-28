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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/417.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 417

*References:*
- [erdosproblems.com/417](https://www.erdosproblems.com/417)
- [Er98] Erdős, Paul, Some of my new and almost new problems and results in combinatorial number
  theory. Number theory (Eger, 1996) (1998), 169-180.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/417.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Set Filter
open scoped Topology

namespace Erdos417

/--
Let$$V'(x)=\#\{\phi(m) : 1\leq m\leq x\}$$and$$V(x)=\#\{\phi(m) \leq x : 1\leq m\}.$$
Does $\lim V(x)/V'(x)$ exist?
-/
@[category research open, AMS 11]
theorem erdos_417.parts.i :
    answer(sorry) ↔ ∃ L : ENNReal, Tendsto (fun x ↦
      ({ k | k ∈ range totient ∧ (k : ℝ) ≤ x }.ncard : ENNReal) /
      ((totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ENNReal))
      atTop (𝓝 L) := by
  sorry

#well_defined_obligations erdos_417.parts.i
attribute [well_defined by all_goals try wd_eventually] erdos_417.parts.i

/--
Is it $>1$?
-/
@[category research open, AMS 11]
theorem erdos_417.parts.ii :
    answer(sorry) ↔ ∃ L > (1 : ENNReal), Tendsto (fun x ↦
      ({ k | k ∈ range totient ∧ (k : ℝ) ≤ x }.ncard : ENNReal) /
      ((totient '' { m | 1 ≤ m ∧ (m : ℝ) ≤ x }).ncard : ENNReal))
      atTop (𝓝 L) := by
  sorry

#well_defined_obligations erdos_417.parts.ii
attribute [well_defined by all_goals try wd_eventually] erdos_417.parts.ii

end Erdos417
