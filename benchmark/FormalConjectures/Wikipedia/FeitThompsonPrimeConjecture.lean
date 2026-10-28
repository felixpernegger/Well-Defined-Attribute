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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Feit-Thompson conjecture on primes

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Feit%E2%80%93Thompson_conjecture)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace FeitThompsonPrimeConjecture

/--
There are no distinct primes $p$ and $q$ such that $\frac{q^p - 1}{q - 1}$ divides $\frac{p^q - 1}{p - 1}$
-/
@[category research open, AMS 11]
theorem feit_thompson_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1) := by
  sorry

#well_defined_obligations feit_thompson_primes
attribute [well_defined by
  all_goals try wd_leaves
  all_goals
    first
      | exact Nat.one_le_pow _ _ hq.pos
      | exact Nat.one_le_pow _ _ hp.pos
      | (have := hq.two_le; omega)
      | (have := hp.two_le; omega)
      | simpa using Nat.sub_dvd_pow_sub_pow q 1 p
      | simpa using Nat.sub_dvd_pow_sub_pow p 1 q
  ] feit_thompson_primes

end FeitThompsonPrimeConjecture
