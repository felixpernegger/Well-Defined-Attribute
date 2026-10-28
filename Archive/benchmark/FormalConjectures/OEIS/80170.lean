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
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjecture relating two characterizations of a set of integers.

Informal Statement:
For an integer $k \ge 2$, the following are equivalent:

1. The greatest common divisor of the binomial coefficients
    $\binom{2k}{k}, \binom{3k}{k}, \dots, \binom{(k+1)k}{k} = 1$.

2. Writing prime factorization of $k$ as
    $k = \prod p_i^{e_i}$, and let
    $P = \max_i p_i^{e_i}$,
    one has $k / P > P$.

This conjecture asserts that the sequence defined by 1. is obtained by
taking 1 off each number in the sequence defined by 2.

*References:*
- [A80170](https://oeis.org/A80170)
- [A51283](https://oeis.org/A51283)
-/

/-! Mirrored from `FormalConjectures/OEIS/80170.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA80170

/--
The gcd of the binomial coefficients
$\binom{2k}{k}, \binom{3k}{k}, \dots, \binom{(k+1)k}{k} = 1$.
-/
@[well_defined for body]
def A (k : ℕ) : Prop :=
  (Finset.range k).gcd (fun i => Nat.choose ((i + 2) * k) k) = 1

/--
Let $P$ be the largest prime power dividing `k`.
Then $k / P > P$.
-/
@[well_defined for body]
def B (k : ℕ) : Prop :=
  let P := ((Nat.divisors k).filter IsPrimePow).max.getD 0
  k / P > P

-- For `k ≥ 2` some prime divides `k`, so `P` is a prime power dividing `k`; for `k = 1` there is no
-- prime power divisor and `P` is the junk `getD … 0 = 0`.
well_defined_iff (k : ℕ) : B k if 2 ≤ k := by
  intro k
  wd_unfold
  constructor
  · rintro ⟨hk0, -, -, -, hne⟩
    by_contra h
    obtain rfl : k = 1 := by omega
    have h1 : Finset.filter IsPrimePow ({1} : Finset ℕ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (by simp [not_isPrimePow_one])
    simp [h1] at hne
    exact hne rfl
  · intro hk
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hmem : p ∈ k.divisors.filter IsPrimePow :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpk, by omega⟩, hp.isPrimePow⟩
    obtain ⟨P, hP⟩ := Finset.max_of_mem hmem
    obtain ⟨hPd, hPpp⟩ := Finset.mem_filter.mp (Finset.mem_of_max hP)
    have hget : ((k.divisors.filter IsPrimePow).max).getD 0 = P := by rw [hP]; rfl
    rw [hget]
    exact ⟨by omega, fun _ => by omega, fun _ _ => trivial, Nat.dvd_of_mem_divisors hPd,
      hPpp.ne_zero⟩

@[category test, AMS 11]
theorem a_2 : ¬A 2 := by unfold A; decide

@[category test, AMS 11]
theorem a_3 : ¬A 3 := by unfold A; decide

@[category test, AMS 11]
theorem a_4 : ¬A 4 := by unfold A; decide

@[category test, AMS 11]
theorem a_5 : ¬A 5 := by unfold A; decide

@[category test, AMS 11]
theorem a_6 : ¬A 6 := by unfold A; decide

/--
Conjecture: The gcd condition is equivalent to the prime power condition.
This has been conjectured by Ralf Stephan.

Both the natural-language proof and its Lean 4 formalization were carried out
by the KLMM MechMath Agent Team; see the `formal_proof` attribute.

*References:*
- [Ralf Stephan, *Prove or Disprove. 100 Conjectures from the OEIS*, 2004, Conjecture 17 (arXiv:math/0409509)](https://arxiv.org/abs/math/0409509)
- [Dakai Guo et al., *A Greatest Common Divisor Criterion of Certain Binomial Coefficients*, 2026 (arXiv:2606.22997)](https://arxiv.org/abs/2606.22997)
-/
@[category research solved, AMS 11,
formal_proof using formal_conjectures at
"https://github.com/guodk/formal-conjectures/blob/0720658844d76a50d48e4baa152eef14d4462907/FormalConjectures/OEIS/80170.lean#L1823"]
theorem gcdCondition_iff_primePowerCondition (k : ℕ) (hk : 2 ≤ k) :
    A k ↔ B (k + 1) := by
  sorry

#well_defined_obligations gcdCondition_iff_primePowerCondition
prove_well_defined gcdCondition_iff_primePowerCondition

end OeisA80170
