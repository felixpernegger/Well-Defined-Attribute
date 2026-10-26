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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/884.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 884

*References:*
- [erdosproblems.com/884](https://www.erdosproblems.com/884)
- [Tao25](https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf)
- [Larsen](https://github.com/Larsen-Daniel/Erdos-884/blob/main/884.pdf)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/884.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos884

/--
The sum $\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i}$ over all pairs of
divisors $d_i < d_j$ of $n$.
-/
@[well_defined if [n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → ∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → ∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n},
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) → (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) → ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n},
    ∀ (x : Fin n.divisors.card), Membership.mem (γ := Finset (Fin n.divisors.card)) Finset.univ x → n ≠ (0 : ℕ) ∧ (∀ (x : Fin (↑x : ℕ)), n ≠ (0 : ℕ)) ∧ (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → n ≠ (0 : ℕ)) ∧ (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) ∧ (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ)) ∧ (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) ∧ (∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n}) ∧ ∀ (x_1 : Fin (↑x : ℕ)), Membership.mem (γ := Finset (Fin (↑x : ℕ))) Finset.univ x_1 → n ≠ (0 : ℕ) ∧ (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} ∧ (↑(↑x_1 : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} ∧ HSub.hSub (α := ℝ) (↑(Nat.nth (fun (x : ℕ) ↦ x ∣ n) (↑x : ℕ)) : ℝ) (↑(Nat.nth (fun (x : ℕ) ↦ x ∣ n) (↑x_1 : ℕ)) : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable abbrev sumDivisorInvPairwiseDifference (n : ℕ) : ℝ :=
    ∑ j : Fin n.divisors.card, ∑ i : Fin  j,
    (1 : ℚ) / (Nat.nth (· ∣ n) j - Nat.nth (· ∣ n) i )

/--
The sum $\sum_{1 \le i < \tau(n)} \frac{1}{d_{i + 1} - d_i}$ over consecutive
divisors of $n$.
-/
@[well_defined if [n ≠ (0 : ℕ),
    (1 : ℕ) ≤ n.divisors.card,
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), n ≠ (0 : ℕ),
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), (1 : ℕ) ≤ n.divisors.card,
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → n ≠ (0 : ℕ),
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → n ≠ (0 : ℕ),
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (1 : ℕ) ≤ n.divisors.card,
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (1 : ℕ) ≤ n.divisors.card,
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → n ≠ (0 : ℕ),
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (1 : ℕ) ≤ n.divisors.card,
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n},
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) → (1 : ℕ) ≤ n.divisors.card → (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} → (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n},
    ∀ (x : Fin (n.divisors.card - (1 : ℕ))), Membership.mem (γ := Finset (Fin (n.divisors.card - (1 : ℕ)))) Finset.univ x → n ≠ (0 : ℕ) ∧ (1 : ℕ) ≤ n.divisors.card ∧ (↑((↑x : ℕ) + (1 : ℕ)) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} ∧ (↑(↑x : ℕ) : ℕ∞) < Set.encard (α := ℕ) {x : ℕ | x ∣ n} ∧ HSub.hSub (α := ℝ) (↑(Nat.nth (fun (x : ℕ) ↦ x ∣ n) ((↑x : ℕ) + (1 : ℕ))) : ℝ) (↑(Nat.nth (fun (x : ℕ) ↦ x ∣ n) (↑x : ℕ)) : ℝ) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable abbrev sumDivisorInvConsecutiveDifference (n : ℕ) : ℝ :=
    ∑ i : Fin (n.divisors.card - 1),
    (1 : ℚ) / (Nat.nth (· ∣ n) (i + 1) - Nat.nth (· ∣ n) i)

/--
For a natural number n, let $1 = d_1 < \dotsc < d_{\tau(n)} = n$ denote the divisors of $n$
in increasing order.
Does it hold that
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \ll 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i}$
for $n \to \infty$, i.e.
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \in O \left( 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i} \right)$?

This conjecture has been **disproved**:
- In September 2025, Terence Tao gave a conditional _negative_ answer assuming the prime tuples
  conjecture, see `erdos_884_false_of_hardy_littlewood` for this implication.
- Daniel Larsen subsequently gave an unconditional disproof.
-/
@[well_defined]
def Erdos884Prop : Prop :=
    sumDivisorInvPairwiseDifference ≪ 1 + sumDivisorInvConsecutiveDifference

/--
For a natural number n, let $1 = d_1 < \dotsc < d_{\tau(n)} = n$ denote the divisors of $n$
in increasing order.
Does it hold that
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \ll 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i}$
for $n \to \infty$, i.e.
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \in O \left( 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i} \right)$?

This conjecture has been **disproved**:
- In September 2025, Terence Tao gave a conditional _negative_ answer assuming the prime tuples
  conjecture, see `erdos_884_false_of_hardy_littlewood` for this implication.
- Daniel Larsen subsequently gave an
  [unconditional disproof](https://github.com/Larsen-Daniel/Erdos-884/blob/main/884.pdf).

*Reference:* [erdosproblems.com/884](https://www.erdosproblems.com/884)
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/f8a51976fd2e66a52b4928c109fb9ae877a1a507/problems/884/Erdos884.lean"]
theorem erdos_884 :
    answer(False) ↔ Erdos884Prop := by
  sorry

-- junk, benign: `Erdos884Prop` is an asymptotic `≪` statement; the divisor sums are junk only at
-- `n = 0`.
#well_defined_obligations erdos_884
attribute [well_defined] erdos_884

/--
In September 2025, Terence Tao gave a conditional _negative_ answer to Erdős problem 884,
disproving it under the assumption of the *qualitative Hardy–Littlewood prime tuples
conjecture*, see Conjecture 1.1 and Theorem 1.1 of
[Tao25](https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf).

The qualitative conjecture states that for every admissible tuple $(h_1, \dotsc, h_k)$ of
integers, i.e. one which avoids at least one residue class modulo $p$ for every prime $p$,
there are infinitely many natural numbers $n$ such that $n + h_1, \dotsc, n + h_k$ are all
prime. Unlike the full Hardy–Littlewood conjecture, it does not give an asymptotic for the
number of such $n$.
-/
@[category research solved, AMS 11]
theorem erdos_884_false_of_hardy_littlewood
    (hHL : ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
      {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite) :
    ¬Erdos884Prop := by
  sorry

-- junk, benign: `Erdos884Prop` is an asymptotic `≪` statement; the divisor sums are junk only at
-- `n = 0`.
#well_defined_obligations erdos_884_false_of_hardy_littlewood
attribute [well_defined] erdos_884_false_of_hardy_littlewood

end Erdos884
