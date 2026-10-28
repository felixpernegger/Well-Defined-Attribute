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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/109909.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjectures associated with A109909

$a(n)$ = number of primes of the form $k(n-k)-1$.

*References:*
- [A109909](https://oeis.org/A109909)
-/

/-! Mirrored from `FormalConjectures/OEIS/109909.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA109909

/--
$a(n)$ is the number of primes of the form $k(n-k)-1$.
This counts the number of distinct prime values in the set $\{k(n-k)-1 | 1 \le k < n\}$.
-/
@[well_defined by
  all_goals
    intro x hx
    simp only [Finset.mem_Ico] at hx
    exact ⟨by omega, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))⟩]
def a (n : ℕ) : ℕ :=
  (Finset.Ico 1 n).image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.card

-- For `1 ≤ k < n`, `k (n - k) ≥ 1`.

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
@[category research open, AMS 11]
theorem conjecture : ∀ n > 3, a n > 0 := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA109909
