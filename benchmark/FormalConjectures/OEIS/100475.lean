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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/100475.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Prime-th recurrence with reversal at each step

$$a(n) = \operatorname{reversal}(p_{a(n-1)})$$
with $a(0)=1$, where $p_k$ is the $k$-th prime number.

*References:*
- [A100475](https://oeis.org/A100475)
-/

/-! Mirrored from `FormalConjectures/OEIS/100475.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA100475

open Nat List

/-- Reverses the base 10 digits of a natural number. -/
@[well_defined]
def reverseDigits (k : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 k |>.reverse)

/-- The primary defining sequence `a`.
a n is the Prime-th recurrence with reversal at each step.
$a(n) = \operatorname{reversal}(p_{a(n-1)})$
with $a(0)=1$, where $p_k$ is the $k$-th prime number (i.e., $p_1=2, p_2=3, \dots$). -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let k := a n
    if k = 0 then 0
    else reverseDigits (Nat.nth Nat.Prime (k - 1))

#well_defined_obligations a
attribute [well_defined by
  all_goals wd_erdos
  ] a

@[category API, AMS 11]
lemma a_succ (n : ℕ) :
    a (n + 1) = if a n = 0 then 0 else reverseDigits (Nat.nth Nat.Prime (a n - 1)) := by
  rfl

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  rw [a_succ]
  rw [a_0]
  simp [Nat.nth_prime_zero_eq_two, reverseDigits]

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  rw [a_succ]
  rw [a_1]
  simp [Nat.nth_prime_one_eq_three, reverseDigits]

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  rw [a_succ]
  rw [a_2]
  simp [Nat.nth_prime_two_eq_five, reverseDigits]

@[category test, AMS 11]
theorem a_4 : a 4 = 11 := by
  rw [a_succ]
  rw [a_3]
  simp [Nat.nth_prime_four_eq_eleven, reverseDigits]
  rfl

/-- Definition of the generalized sequence starting at x. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
noncomputable def aStartAt (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 =>
    let k := aStartAt x n
    if k = 0 then 0
    else reverseDigits (Nat.nth Nat.Prime (k - 1))

#well_defined_obligations aStartAt
attribute [well_defined by
  all_goals wd_erdos
  ] aStartAt

/-- A sequence $f : \mathbb{N} \to \mathbb{N}$ is ultimately periodic if there exist
$N, P \in \mathbb{N}$, with $P>0$, such that for all $n \ge N$, $f(n+P) = f(n)$. -/
@[well_defined]
def IsUltimatelyPeriodic (f : ℕ → ℕ) : Prop :=
  ∃ N P, P > 0 ∧ ∀ n, n ≥ N → f (n + P) = f n

/-- The totalized recurrence stays at zero when initialized at zero. The OEIS recurrence itself
uses one-based prime indices, so this is a boundary behavior of the formalization rather than a
term of the original sequence. -/
@[category API, AMS 11]
lemma aStartAt_zero (n : ℕ) : aStartAt 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [aStartAt, ih]

/--
If zero is admitted as a starting value, then a start other than $1$ does go into a loop: the
sequence starting at zero is constant. This records the degenerate answer created by totalizing
the one-based prime recurrence at index zero.
-/
@[category research solved, AMS 11]
theorem conjecture_with_zero :
    answer(True) ↔ ∃ x : ℕ, x ≠ 1 ∧ IsUltimatelyPeriodic (aStartAt x) := by
  change True ↔ _
  constructor
  · intro _
    refine ⟨0, by omega, 0, 1, by omega, ?_⟩
    intro n _
    rw [aStartAt_zero, aStartAt_zero]
  · intro _
    trivial

#well_defined_obligations conjecture_with_zero
attribute [well_defined] conjecture_with_zero

/--
Starting at a positive value other than $a(0) = 1$, does this sequence ever go into a loop?

The positivity hypothesis is required because the source recurrence uses the one-based prime index
`p₁ = 2`; the `x = 0` branch above is only an artifact of making `aStartAt` total on `ℕ`.
-/
@[category research open, AMS 11]
theorem conjecture :
    answer(sorry) ↔ ∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ IsUltimatelyPeriodic (aStartAt x) := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA100475
