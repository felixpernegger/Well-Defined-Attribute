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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/113257.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Ascending descending base exponent transform of squares

a n is $\sum_{i=1}^n (i^2)^((n-i+1)^2)$.

*References:*
- [A113257](https://oeis.org/A113257)
-/

/-! Mirrored from `FormalConjectures/OEIS/113257.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA113257

/-- a n is the ascending descending base exponent transform of squares -/
@[well_defined if [∀ x ∈ Finset.Icc (1 : ℕ) n, x ≤ n]
  by all_goals try wd_conds]
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (i ^ 2) ^ ((n - i + 1) ^ 2)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 266 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 268722 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 4682453347 := by decide

/--
The smallest prime in this sequence is $a(2) = 5$. What is the next prime?
-/
@[category research open, AMS 11]
theorem conjecture1 :
    answer(sorry) = a (sInf {n : ℕ | 2 < n ∧ (a n).Prime}) := by
  sorry

-- junk, benign: if no further prime term exists, the `sInf` is the junk `sInf ∅ = 0` and the answer
-- is `a 0 = 0` (empty sum), a value no term `a n`, `n ≥ 1`, takes; so it encodes "none" without
-- clashing with a genuine answer.
#well_defined_obligations conjecture1
attribute [well_defined by
  all_goals try exact OrderBot.bddBelow _
  ] conjecture1

/--
What is the first square value after 1?
-/
@[category research open, AMS 11]
theorem conjecture2 :
    answer(sorry) = a (sInf {n : ℕ | 1 < n ∧ IsSquare (a n)}) := by
  sorry

-- junk, benign: if no further square term exists, the `sInf` is the junk `sInf ∅ = 0` and the answer
-- is `a 0 = 0` (empty sum), a value no term `a n`, `n ≥ 1`, takes; so it encodes "none" without
-- clashing with a genuine answer.
#well_defined_obligations conjecture2
attribute [well_defined by
  all_goals try exact OrderBot.bddBelow _
  ] conjecture2

end OeisA113257
