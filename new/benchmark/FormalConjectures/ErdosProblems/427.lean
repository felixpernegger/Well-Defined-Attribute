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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/427.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 427

*Reference:* [erdosproblems.com/427](https://www.erdosproblems.com/427)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/427.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

namespace Erdos427

/--
The predicate that for every $n$ and $d$, there exists $k$ such that
$$
  d \mid p_{n + 1} + \cdots + p_{n + k},
$$
where $p_r$ denotes the $r$th prime?
-/
@[well_defined]
def erdos427 : Prop := ∀ (n d : ℕ),
    -- Need to allow `n = 0` since we're counting primes from `0` rather than `1`
    -- `d` needs to be `≠ 0` since the sum is never `0`!
    d ≠ 0 → ∃ k, k ≠ 0 ∧
    d ∣ ∑ i ∈ Finset.Ico n (n + k), i.nth Nat.Prime

-- `Nat.nth Nat.Prime` is defined everywhere: the primes are infinite.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff : erdos427 if [] := by
-- |   wd_unfold; simp only [iff_true]
-- |   intros
-- |   rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]; exact ENat.natCast_lt_top _

/--
The statement of Shiu's theorem:
for any $k \geq 1$ and $(a, q) = 1$ there exist infinitely many $k$-tuples of consecutive primes
$p_m, \dots, p_{m + k - 1}$ all of which are congruent to $a$ modulo $q$.

[Sh00] Shiu, D. K. L., _Strings of congruent primes_. J. London Math. Soc. (2) (2000), 359-373.
-/
@[well_defined]
def ShiuTheorem : Prop := ∀ (k a q : ℕ), 1 ≤ k → 1 ≤ q → a.gcd q = 1 →
    { m : ℕ | ∀ p ∈ (Finset.Ico m (m + k)).image (Nat.nth Nat.Prime), p ≡ a [MOD q]}.Infinite

-- `Nat.nth Nat.Prime` is defined everywhere: the primes are infinite.
-- port: old `well_defined_iff` (its conditions are those of the definition above now; the proof may help to prove them):
-- | well_defined_iff : ShiuTheorem if [] := by
-- |   wd_unfold; simp only [iff_true]
-- |   intros
-- |   rw [Set.Infinite.encard_eq Nat.infinite_setOfPred_prime]; exact ENat.natCast_lt_top _


/--
**Shiu's theorem**: for any $k \geq 1$ and $(a, q) = 1$ there exist infinitely many $k$-tuples of consecutive primes
$p_m, \dots, p_{m + k - 1}$ all of which are congruent to $a$ modulo $q$.

This is stated ahead of `erdos_427` because the formal proof linked there assumes it, and the
`assuming` clause must name a declaration that already exists.

[Sh00] Shiu, D. K. L., _Strings of congruent primes_. J. London Math. Soc. (2) (2000), 359-373.
-/
@[category research solved, AMS 11]
theorem erdos_427.variants.shiu : ShiuTheorem := by
  sorry

#well_defined_obligations erdos_427.variants.shiu
attribute [well_defined] erdos_427.variants.shiu


/--
**Erdős Problem 427**: is it true that, for every $n$ and $d$, there exists $k$ such that
$$
  d \mid p_{n + 1} + \cdots + p_{n + k},
$$
where $p_r$ denotes the $r$th prime?
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/Jayyhk/erdos-lean/blob/main/problems/427/Erdos427.lean"]
theorem erdos_427 : answer(True) ↔ erdos427 := by
  sorry

#well_defined_obligations erdos_427
attribute [well_defined] erdos_427


/--
Cedric Pilatte has observed that a positive solution to Erdős Problem 427 follows from Shiu's theorem.
-/
@[category research solved, AMS 11]
theorem erdos_427.variants.of_shiu (H : ShiuTheorem) : erdos427 := by
  sorry

#well_defined_obligations erdos_427.variants.of_shiu
attribute [well_defined] erdos_427.variants.of_shiu

end Erdos427
