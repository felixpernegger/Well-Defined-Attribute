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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/67720.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjectures associated with A067720

A067720 lists numbers $k$ such that $\varphi(k^2 + 1) = k \cdot \varphi(k + 1)$,
where $\varphi$ is Euler's totient function.

The sequence exhibits a strong connection to primes: for almost all terms $k$,
$k + 1$ is prime. The conjecture states that $k = 8$ is the only exception.

*References:*
- [A067720](https://oeis.org/A067720)
-/

/-! Mirrored from `FormalConjectures/OEIS/67720.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA67720

open Nat

/-- A number $k$ is in the sequence A067720 if $\varphi(k^2 + 1) = k \cdot \varphi(k + 1)$. -/
@[well_defined]
def A (k : ℕ) : Prop :=
  φ (k ^ 2 + 1) = k * φ (k + 1)

/-- $1$ is in the sequence A067720. -/
@[category test, AMS 11]
theorem a_1 : A 1 := by norm_num [A]

/-- $2$ is in the sequence A067720. -/
@[category test, AMS 11]
theorem a_2 : A 2 := by
  simp +decide only [A]

/-- $4$ is in the sequence A067720. -/
@[category test, AMS 11]
theorem a_4 : A 4 := by
  simp +decide only [A]

/-- $6$ is in the sequence A067720. -/
@[category test, AMS 11]
theorem a_6 : A 6 := by
  simp +decide only [A]

/-- $8$ is in the sequence A067720. -/
@[category test, AMS 11]
theorem a_8 : A 8 := by
  simp +decide only [A]

/-- $10$ is in the sequence A067720. -/
@[category test, AMS 11]
theorem a_10 : A 10 := by
  simp +decide only [A]

/-- If $k + 1$ and $k^2 + 1$ are both prime, then $k$ is in the sequence. -/
@[category textbook, AMS 11]
theorem a_of_primes {k : ℕ} (hk : (k + 1).Prime) (hk' : (k ^ 2 + 1).Prime) : A k := by
  rw [A, totient_prime hk', totient_prime hk, Nat.add_sub_cancel, Nat.add_sub_cancel, sq]

#well_defined_obligations a_of_primes
attribute [well_defined] a_of_primes

/-- For members of the sequence other than $8$, we have $k + 1$ is prime. -/
@[category research open, AMS 11]
theorem prime_add_one_of_a {k : ℕ} (h : A k) (hne : k ≠ 8) : (k + 1).Prime := by
  sorry

#well_defined_obligations prime_add_one_of_a
attribute [well_defined] prime_add_one_of_a

end OeisA67720
