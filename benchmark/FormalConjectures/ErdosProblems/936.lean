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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/936.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 936

*Reference:* [erdosproblems.com/936](https://www.erdosproblems.com/936)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/936.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Nat

namespace Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
@[well_defined]
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/-- Is $2^n + 1$ powerful for finitely many $n$? -/
@[category research open, AMS 11]
theorem erdos_936.variants.two_pow_add_one :
   answer(sorry) ↔ EventuallyNotPowerful (2 ^ · + 1) := by
  sorry

#well_defined_obligations erdos_936.variants.two_pow_add_one
attribute [well_defined] erdos_936.variants.two_pow_add_one

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
@[category research open, AMS 11]
theorem erdos_936.variants.two_pow_sub_one :
   answer(sorry) ↔ EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

#well_defined_obligations erdos_936.variants.two_pow_sub_one
attribute [well_defined] erdos_936.variants.two_pow_sub_one

/-- Is $n! + 1$ powerful for finitely many $n$? -/
@[category research open, AMS 11]
theorem erdos_936.variants.factorial_add_one :
   answer(sorry) ↔ EventuallyNotPowerful (·! + 1) := by
  sorry

#well_defined_obligations erdos_936.variants.factorial_add_one
attribute [well_defined] erdos_936.variants.factorial_add_one

/-- Is $n! - 1$ powerful for finitely many $n$? -/
@[category research open, AMS 11]
theorem erdos_936.variants.factorial_sub_one :
   answer(sorry) ↔ EventuallyNotPowerful (·! - 1) := by
  sorry

#well_defined_obligations erdos_936.variants.factorial_sub_one
attribute [well_defined] erdos_936.variants.factorial_sub_one

end Erdos936
