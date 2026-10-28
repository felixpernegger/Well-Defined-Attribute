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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/135508.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Recurrence involving LCM: $a(n) = x(n+1)/x(n) - 2$

$a(n) = x(n+1)/x(n) - 2$ where $x(1)=1$ and $x(n) = 2 x(n-1) + \operatorname{lcm}(x(n-1),n)$
for $n > 1$.

*References:*
- [A135508](https://oeis.org/A135508)-/

/-! Mirrored from `FormalConjectures/OEIS/135508.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA135508

/-- Auxiliary sequence $x(n)$ with $x(1)=1$ and $x(n) = 2 x(n-1) + \operatorname{lcm}(x(n-1),n)$. -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
def x : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 1 => 2 * x n + Nat.lcm (x n) (n + 1)

#well_defined_obligations x
attribute [well_defined] x

/-- $a(n) = x(n+1)/x(n) - 2$ for $n \ge 1$, and $a(0) = 0$. -/
@[well_defined by
  all_goals
    have hx : ∀ m, x (m + 1) ≠ 0 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show x (m + 1 + 1) = 2 * x (m + 1) + Nat.lcm (x (m + 1)) (m + 1 + 1) from rfl]
        omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrec : x (m + 1 + 1) = 2 * x (m + 1) + Nat.lcm (x (m + 1)) (m + 1 + 1) := rfl
    have hd : x (m + 1) ∣ x (m + 1 + 1) :=
      hrec ▸ dvd_add (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _)
  all_goals first
    | exact hd
    | exact hx m
    | (rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (hx m)), hrec]; omega)]
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (x (n + 1) / x n) - 2

-- For `n ≥ 1`, `x (n + 1) = 2 x n + lcm (x n) (n + 1)` is a multiple of `x n ≠ 0`, at least
-- `2 x n`.

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by rfl

/--
Conjecture: For prime $p$ such that $p-2$ is not a prime, $a(p-1) = p$.
- _Bill McEachen_, Sep 26 2025
-/
@[category research open, AMS 11]
theorem conjecture (p : ℕ) (hp : p.Prime) (hp_twin : ¬ (p - 2).Prime) : a (p - 1) = p := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined by
  all_goals exact hp.two_le
  ] conjecture

end OeisA135508
