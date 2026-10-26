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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/886.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 886

*References:*
- [erdosproblems.com/886](https://www.erdosproblems.com/886)
- [ErRo97] Erdős, Paul and Rosenfeld, Moshe, The factor-difference set of integers. Acta Arith.
  (1997), 353--359.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/886.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat Filter

namespace Erdos886

/--
The set of divisors of $n$ in the interval $(n^{1/2}, n^{1/2} + n^{1/2-\epsilon})$.
-/
@[well_defined if [n ≠ (0 : ℕ),
    ∀ (x : ℕ), n ≠ (0 : ℕ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (0 : ℝ) ≤ (↑n : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (0 : ℝ) ≤ (↑n : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (0 : ℝ) ≤ (↑n : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (0 : ℝ) ≤ (↑n : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (0 : ℝ) ≤ (↑n : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) → (0 : ℝ) ≤ (↑n : ℝ) → ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) → (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) → HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ),
    ∀ x ∈ n.divisors, (2 : ℝ) ≠ (0 : ℝ) ∧ (0 : ℝ) ≤ (↑n : ℝ) ∧ ((↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) ∧ ((↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) ∧ (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) ∧ (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (0 : ℝ) ≤ (↑n : ℝ)) ∧ (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (2 : ℝ) ≠ (0 : ℝ)) ∧ (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ)) ∧ (HPow.hPow (α := ℝ) (↑n : ℝ) (1 / 2 : ℝ) < (↑x : ℝ) → (↑n : ℝ) = (0 : ℝ) → (0 : ℝ) ≤ (1 / 2 : ℝ) - ε)]
  by all_goals try wd_conds]
noncomputable def Erdos886Divisors (n : ℕ) (ε : ℝ) (C : ℝ) : Finset ℕ :=
  (divisors n).filter (fun d =>
    (n : ℝ) ^ (1/2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1/2 : ℝ) + C * (n : ℝ) ^ (1/2 - ε))

/--
Let $\epsilon>0$. Is it true that, for all large $n$, the number of divisors of $n$ in
$(n^{1/2},n^{1/2}+n^{1/2-\epsilon})$ is $O_\epsilon(1)$?

Erdős attributes this conjecture to Ruzsa.
-/
@[category research open, AMS 11]
theorem erdos_886 :
    answer(sorry) ↔ ∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop, (Erdos886Divisors n ε 1).card ≤ K := by
  sorry

#well_defined_obligations erdos_886
attribute [well_defined] erdos_886

/--
Erdős and Rosenfeld [ErRo97] proved that there are infinitely many $n$ such that there are
four divisors of $n$ in $(n^{1/2},n^{1/2}+16n^{1/4})$.
-/
@[category research solved, AMS 11]
theorem erdos_886.variants.rosenfeld_infinite :
    Set.Infinite {n | 4 ≤ (Erdos886Divisors n (1/4) 16).card} := by
  sorry

-- junk, benign: `Nat.divisors n` is junk only at `n = 0`, where `divisors 0 = ∅` keeps `0` out of
-- the set; a single value does not affect whether the set is infinite.
#well_defined_obligations erdos_886.variants.rosenfeld_infinite
attribute [well_defined] erdos_886.variants.rosenfeld_infinite

/--
Erdős and Rosenfeld [ErRo97] proved that, for any constant $C>0$, all large $n$ have at most
$1+C^2$ many divisors in $[n^{1/2}, n^{1/2}+Cn^{1/4}]$.
-/
@[category research solved, AMS 11]
theorem erdos_886.variants.rosenfeld_bound :
    ∀ C > 0, ∀ᶠ (n : ℕ) in atTop,
    ((divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card
      ≤ 1 + C ^ 2 := by
  sorry

#well_defined_obligations erdos_886.variants.rosenfeld_bound
attribute [well_defined] erdos_886.variants.rosenfeld_bound

end Erdos886
