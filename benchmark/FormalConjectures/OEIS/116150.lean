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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/116150.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# $a(n) = \sum_{j=1}^{n} (3^j + (-2)^j)$

*References:*
- [A116150](https://oeis.org/A116150)
-/

/-! Mirrored from `FormalConjectures/OEIS/116150.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA116150

open BigOperators

/-- a n is the sum of $3^j + (-2)^j$ for j from 1 to n. -/
@[well_defined by
  all_goals
    refine Finset.sum_nonneg fun j _ => ?_
    have h1 : |((-2 : ℤ)) ^ j| = 2 ^ j := by rw [abs_pow]; norm_num
    have h2 : (2 : ℤ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h3 := neg_abs_le ((-2 : ℤ) ^ j)
    linarith]
def a (n : ℕ) : ℕ :=
  (∑ j ∈ Finset.Icc 1 n, ((3 : ℤ) ^ j + ((-2) : ℤ) ^ j)).toNat

-- Every term is nonnegative: `|(-2) ^ j| = 2 ^ j ≤ 3 ^ j`.

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 14 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 33 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 130 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 341 := by decide

/--
First primes are $a(11) = 264353$ and $a(17) = 193622861$.
Additional primes: $a(71)$, $a(91)$, $a(431)$.
What is the next prime?
-/
@[category research open, AMS 11]
theorem conjecture : answer(sorry) = a (sInf {n : ℕ | 431 < n ∧ (a n).Prime}) := by
  sorry

-- junk, benign: if no further prime term exists, the `sInf` is the junk `sInf ∅ = 0` and the answer
-- is `a 0 = 0` (empty sum), a value no term `a n`, `n ≥ 1`, takes; so it encodes "none" without
-- clashing with a genuine answer.
#well_defined_obligations conjecture
attribute [well_defined by
  all_goals try exact OrderBot.bddBelow _
  ] conjecture

end OeisA116150
