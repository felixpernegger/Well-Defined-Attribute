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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/114216.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Largest odd divisor of $a(n-1) + \textrm{prime}(n)$

$a(0)=0$; thereafter $a(n)$ = largest odd divisor of $a(n-1) + \textrm{prime}(n)$.

*References:*
- [A114216](https://oeis.org/A114216)
-/

/-! Mirrored from `FormalConjectures/OEIS/114216.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA114216

/--
The primary defining sequence `a`.
$a(n)$ is the largest odd divisor of $a(n-1) + \textrm{prime}(n)$.
-/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 =>
    let pN : ℕ := Nat.nth Nat.Prime n'
    let prevA : ℕ := a n'
    let sumVal : ℕ := prevA + pN
    let nu2 : ℕ := padicValNat 2 sumVal
    sumVal / (2 ^ nu2)

#well_defined_obligations a
attribute [well_defined by
  all_goals first
    | wd_erdos
    | exact pow_padicValNat_dvd
    | (have := (Nat.prime_nth_prime n').two_le; omega)
  ] a

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  change (0 + Nat.nth Nat.Prime 0) / 2 ^ padicValNat 2 (0 + Nat.nth Nat.Prime 0) = 1
  rw [Nat.nth_prime_zero_eq_two]
  native_decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  change (a 1 + Nat.nth Nat.Prime 1) / 2 ^ padicValNat 2 (a 1 + Nat.nth Nat.Prime 1) = 1
  rw [a_1, Nat.nth_prime_one_eq_three]
  native_decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  change (a 2 + Nat.nth Nat.Prime 2) / 2 ^ padicValNat 2 (a 2 + Nat.nth Nat.Prime 2) = 3
  rw [a_2, Nat.nth_prime_two_eq_five]
  native_decide

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by
  change (a 3 + Nat.nth Nat.Prime 3) / 2 ^ padicValNat 2 (a 3 + Nat.nth Nat.Prime 3) = 5
  rw [a_3, Nat.nth_prime_three_eq_seven]
  native_decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  change (a 4 + Nat.nth Nat.Prime 4) / 2 ^ padicValNat 2 (a 4 + Nat.nth Nat.Prime 4) = 1
  rw [a_4, Nat.nth_prime_four_eq_eleven]
  native_decide

/--
Is $a(33900)$ the last term equal to $1$?
-/
@[category research open, AMS 11]
theorem conjecture :
  answer(sorry) ↔ ∀ n > 33900, a n ≠ 1 := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA114216
