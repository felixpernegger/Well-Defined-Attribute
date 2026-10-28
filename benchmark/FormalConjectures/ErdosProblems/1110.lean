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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/1110.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 1110

*Reference:* [Erdős Problem 1110](https://www.erdosproblems.com/1110)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/1110.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/ErdosProblems/246.lean`, which the upstream file imports.

namespace Erdos246

/-- The set $\{a^k b^l : k,l \geq 0\}$. -/
@[well_defined]
def Gamma (a b : ℕ) : Set ℕ :=
  {x | ∃ k l : ℕ, x = a ^ k * b ^ l}

/--
Let $(a,b)=1$. The set $\{a^kb^l: k,l\geq 0\}$ is complete - that is, every large integer is the sum of distinct integers of the form $a^kb^l$ with $k,l\geq 0$.

We state the nontrivial case $a,b\geq 2$, proved by Birch [Bi59].
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos246.lean"]
theorem erdos_246 (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    IsAddComplete (Gamma a b) := by
  sorry

end Erdos246

namespace Erdos1110

/--
$n$ is representable with respect to $p$ and $q$ if it is the sum of a finite
divisibility antichain of terms of the form $p^kq^l$.
-/
@[well_defined]
def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Erdos246.Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n

/--
Let $p>q\geq 2$ be two coprime integers. We call $n$ representable if it is the sum of
integers of the form $p^kq^l$, none of which divide each other.

If $\{p,q\}\neq \{2,3\}$ then what can be said about the density of non-representable
numbers? Are there infinitely many coprime non-representable numbers, that is, an infinite
family of pairwise coprime non-representable integers?
-/
@[category research open, AMS 5 11]
theorem erdos_1110 :
    answer(sorry) ↔ ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n := by
  sorry

#well_defined_obligations erdos_1110
attribute [well_defined] erdos_1110

end Erdos1110
