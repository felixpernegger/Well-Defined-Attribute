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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Superperfectnumbers.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# (m,k)-perfect numbers

An integer `n : ℤ` is `(m,k)-perfect` if `σᵐ(n) = kn` where `σᵐ` is the mᵗʰ iterate of the
sum of divisors function.

*References:*
 - [Wikipedia](https://en.wikipedia.org/wiki/Superperfect_number#Generalizations)
 - [Wikipedia](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/Superperfectnumbers.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open ArithmeticFunction.sigma

namespace Superperfect

/--
A positive integer $n$ is $(m,k)$-perfect if $\sigma^m(n) = kn$ where $\sigma^m$ is the $m$-th iterate of $σ$.
-/
@[well_defined if [(0 : ℕ) < n → ∀ i < m, (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → y ≠ (0 : ℕ)) → ∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → y ≠ (0 : ℕ),
    (0 : ℕ) < n → ∀ i < m, (∀ (y : ℕ), Membership.mem (γ := Set ℕ) ∅ y → y ≠ (0 : ℕ)) ∧ WellDefined.rawIterate (fun (x : ℕ) ↦ (σ (1 : ℕ) : ℕ → ℕ) x) i n ≠ (0 : ℕ)]
  by all_goals try wd_conds]
def PerfectFor (n m k : ℕ) : Prop := 0 < n ∧ Nat.iterate (fun x => σ 1 x) m n = k * n

/-- There does not exist a $(2,5)$-perfect number -/
@[category research open, AMS 11]
theorem twoFivePerfect : ¬ ∃ n, PerfectFor n 2 5 := by
  sorry

#well_defined_obligations twoFivePerfect
attribute [well_defined by
  -- sorry: for `n > 0` the iterates of `σ 1` stay positive (`σ 1 x ≥ x`).
  all_goals sorry
  ] twoFivePerfect

end Superperfect
