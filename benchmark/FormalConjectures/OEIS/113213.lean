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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/113213.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Smallest number $m$ such that $2^n - m$ and $2^n + m$ are primes


*References:*
- [A113213](https://oeis.org/A113213)
-/

/-! Mirrored from `FormalConjectures/OEIS/113213.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA113213

open Nat

/--
a n is the smallest number m such that $2^n - m$ and $2^n + m$ are primes.
Computed by checking elements from $0$ to $2^n$, as any larger $m$ would make
$2^n - m = 0$ which is not prime.
-/
@[well_defined if [∀ (m : ℕ), m ≤ (2 : ℕ) ^ n]
  by all_goals try wd_conds]
def a (n : ℕ) : ℕ :=
  let s := (List.range (2^n + 1)).filter (fun m => (2^n - m).Prime ∧ (2^n + m).Prime)
  s.headD 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 9 := by decide

/--
Conjecture: $a(n) = O(n^3)$.

The source defines $a(n)$ as the least $m$ with $2^n - m$ and $2^n + m$ prime, so it
implicitly asserts that such an $m$ exists. Since `a n = 0` when no such $m$ exists, the
existence of a prime pair is stated explicitly for all sufficiently large $n$.
-/
@[category research open, AMS 11]
theorem conjecture :
    (∀ᶠ n : ℕ in Filter.atTop, ∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime) ∧
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n ^ 3 : ℝ)) := by
  sorry

-- junk, self-refuting: `2 ^ n - m` truncates to `0` for `m > 2 ^ n`, and `Nat.Prime 0` is false, so
-- such `m` are never witnesses (in the first conjunct and in the `filter` of `a n`). For `a n` the
-- checker also asks `m ≤ 2 ^ n` for every `m`, not only for `m ∈ List.range (2 ^ n + 1)`, where it
-- holds: the `List.filter` predicate gets no membership hypothesis (tool limitation).
#well_defined_obligations conjecture
attribute [well_defined by all_goals try wd_eventually] conjecture

end OeisA113213
