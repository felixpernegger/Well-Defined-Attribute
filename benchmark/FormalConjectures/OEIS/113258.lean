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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/113258.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ascending descending base exponent transform of factorials

*References:*
- [A113258](https://oeis.org/A113258)
-/

/-! Mirrored from `FormalConjectures/OEIS/113258.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA113258

open Nat

/--
The primary defining sequence `a`.
$a(n)$ is the ascending descending base exponent transform of factorials.
$$a(n) = \sum_{i = 1}^n (i!) ^ {(n-i+1)!}$$
-/
@[well_defined if [∀ x ∈ Finset.range n, x ≤ n]
  by all_goals try wd_conds]
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (i + 1)! ^ (n - i)!

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 11 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 125 := by rfl

/--
Is there a nontrivial power after $a(4) = 5^3$?
-/
@[category research open, AMS 11]
theorem conjecture :
  answer(sorry) ↔ ∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b ^ e := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA113258
