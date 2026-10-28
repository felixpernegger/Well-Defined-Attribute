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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/4.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 4

*Reference:* [erdosproblems.com/4](https://www.erdosproblems.com/4)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/4.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Real

namespace Erdos4

-- junk, benign: `log`s of numbers `≤ 0` and the division by `(log log log n) ^ 2 = 0` only occur
-- for the finitely many `n ≤ 15` (`log log log n > 0` iff `n > e ^ e`), which cannot change
-- whether the set of `n` is infinite (old: reported at `erdos_4` and `erdos_4.variants.rankin`,
-- which pass now). The `Nat.nth Nat.Prime` obligations are proved (`wd_erdos`).
@[well_defined by all_goals try wd_erdos]
def Erdos4For (C : ℝ) : Prop :=
  {n : ℕ | (n + 1).nth Nat.Prime - n.nth Nat.Prime >
    C * log (log n) * log (log (log (log n))) / (log (log (log n))) ^ 2 * log n}.Infinite

/--
Is it true that, for any $C > 0$, there infinitely many $n$ such that:
$$
  p_{n + 1} - p_n > C \frac{\log\log n\log\log\log\log n}{(\log\log\log n) ^ 2}\log n
$$
-/
@[category research solved, AMS 11]
theorem erdos_4 : answer(True) ↔ (∀ C > 0, Erdos4For C) := by
  sorry

-- port: passes in new; old: `junk, benign` through `Erdos4For`, whose junk is now reported (and
-- triaged) at `Erdos4For` itself.
#well_defined_obligations erdos_4
attribute [well_defined] erdos_4

/-- Rankin's theorem: there exists a positive constant $C$ such that `Erdos4For C` holds. -/
@[category research solved, AMS 11]
theorem erdos_4.variants.rankin :
    ∃ C > 0, Erdos4For C := by
  sorry

-- port: passes in new; old: `junk, benign` through `Erdos4For`, whose junk is now reported (and
-- triaged) at `Erdos4For` itself.
#well_defined_obligations erdos_4.variants.rankin
attribute [well_defined] erdos_4.variants.rankin

end Erdos4
