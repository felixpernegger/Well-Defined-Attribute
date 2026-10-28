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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/109908.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjectures associated with A109908

$a(n)$ = greatest prime of the form $k(n-k)-1$, or $0$ if no such prime exists.

*References:*
- [A109908](https://oeis.org/A109908)
-/

/-! Mirrored from `FormalConjectures/OEIS/109908.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA109908

/--
$a(n)$ = greatest prime of the form $k(n-k)-1$, or $0$ if no such prime exists.
-/
@[well_defined if [(2 : ℕ) ∣ n,
    ∀ (x : ℕ), (2 : ℕ) ∣ n,
    ∀ x ∈ Finset.Icc (1 : ℕ) (n / (2 : ℕ)), x ≤ n → x ≤ n,
    ∀ x ∈ Finset.Icc (1 : ℕ) (n / (2 : ℕ)), x ≤ n ∧ (1 : ℕ) ≤ x * (n - x),
    ∀ (x x : ℕ), (2 : ℕ) ∣ n,
    ∀ (x x : ℕ), x ∈ Finset.Icc (1 : ℕ) (n / (2 : ℕ)) → x ≤ n → x ≤ n,
    ∀ (x x : ℕ), x ∈ Finset.Icc (1 : ℕ) (n / (2 : ℕ)) → x ≤ n ∧ (1 : ℕ) ≤ x * (n - x)]
  by all_goals try wd_conds]
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.sup id

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := by decide

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
@[category research open, AMS 11]
theorem conjecture : ∀ n > 3, a n > 0 := by
  sorry

-- junk, benign: `k` ranges over `1 … n / 2`, which truncates for odd `n`; `k (n - k)` is symmetric,
-- so the floor is the intended range. The rest holds (`1 ≤ k (n - k)` for `1 ≤ k ≤ n / 2`), and the
-- `sup` of no primes is the documented `0`.
#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA109908
