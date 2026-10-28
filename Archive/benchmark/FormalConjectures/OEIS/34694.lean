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
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Smallest prime $\equiv 1 \pmod n$

$$a(n) = \min \{p \in \mathbb{P} \mid p \equiv 1 \pmod n\}$$

*References:*
- [A034694](https://oeis.org/A034694)-/

/-! Mirrored from `FormalConjectures/OEIS/34694.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA34694

/-- Smallest prime $\equiv 1 \pmod n$. -/
@[well_defined for body]
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ n ∣ (p - 1)}

-- Primes `≡ 1 mod n` exist for `n ≠ 0` (`Nat.exists_prime_gt_modEq_one`); for `n = 0` the set is
-- empty and `a 0` is the junk `sInf ∅ = 0`.
well_defined_iff (n : ℕ) : a n if 0 < n := by
  intro n
  wd_unfold
  constructor
  · rintro ⟨-, ⟨p, hp, hd⟩, -⟩
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [zero_dvd_iff] at hd
      have := hp.two_le
      omega
    · exact h
  · intro h
    obtain ⟨p, hp, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 h.ne'
    exact ⟨fun p hp => hp.one_lt.le, ⟨p, hp, (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm⟩,
      OrderBot.bddBelow _⟩

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 7 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 5 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 5. -/
@[category test, AMS 11]
theorem a_5 : a 5 = 11 := IsLeast.csInf_eq <| by decide

/--
"Conjecture: $a(n) < n^2$ for $n > 1$. - _Thomas Ordowski_, Dec 19 2016"-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) : a n < n ^ 2 := by
  sorry

#well_defined_obligations conjecture
prove_well_defined conjecture

end OeisA34694
