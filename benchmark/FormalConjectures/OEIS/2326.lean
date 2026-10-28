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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/2326.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Multiplicative order of 2 mod $2n+1$

The multiplicative order of 2 modulo $2n+1$.
In other words, the least $m > 0$ such that $2n+1$ divides $2^m - 1$.

*References:*
- [A002326](https://oeis.org/A002326)-/

/-! Mirrored from `FormalConjectures/OEIS/2326.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA2326

/-- The multiplicative order of 2 modulo $2n+1$. -/
-- `2` is a unit modulo the odd number `2 n + 1`, hence of finite order.
@[well_defined by
  have h : IsUnit ((2 : ℕ) : ZMod (2 * n + 1)) :=
    (ZMod.isUnit_iff_coprime 2 (2 * n + 1)).2 (Nat.coprime_two_left.2 (odd_two_mul_add_one n))
  exact_mod_cast h.isOfFinOrder]
noncomputable def a (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (2 * n + 1))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  dsimp [a]
  exact Subsingleton.orderOf_eq (2 : ZMod 1)

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m; decide⟩

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/--
If $p$ is an odd prime then $a((p^3-1)/2) = p \cdot a((p^2-1)/2)$.
Because otherwise $a((p^3-1)/2) < p \cdot a((p^2-1)/2)$ iff $a((p^3-1)/2) = a((p-1)/2)$
for a prime $p$. Equivalently $p^3$ divides $2^{p-1}-1$, but no such prime $p$ is known.
- Thomas Ordowski, Feb 10 2014
-/
@[category research open, AMS 11]
theorem conjecture1 (p : ℕ) (hp : p.Prime) (hp_odd : p ≠ 2) :
    a ((p ^ 3 - 1) / 2) = p * a ((p ^ 2 - 1) / 2) := by
  sorry

#well_defined_obligations conjecture1
-- `p ^ k` is odd and positive, so `p ^ k - 1` is even.
attribute [well_defined by
  all_goals have ho : Odd p := hp.eq_two_or_odd'.resolve_left hp_odd
  all_goals first
    | exact Nat.one_le_pow _ _ hp.pos
    | exact even_iff_two_dvd.1 (Nat.Odd.sub_odd ho.pow odd_one)
  ] conjecture1

/--
A generalization of the previous conjecture: For each $k \ge 2$, if $p$ is an odd prime
then $a((p^{k+1}-1)/2) = p \cdot a((p^k-1)/2)$.
Computer testing of this generalized conjecture shows that there is no counterexample for $k$
and $p$ both up to 1000.
- [Ahmad J. Masad](https://oeis.org/wiki/User:Ahmad_J._Masad), Oct 17 2020

The two are in fact equivalent. Its $k = 2$ instance is `conjecture1`. Conversely, write
$d = \operatorname{ord}_{p^2}(2)$. `conjecture1` for $p$ says
$v_p(2^d - 1) = 2$, and lifting the exponent for the odd prime $p$ then gives
$v_p(2^{d p^t} - 1) = 2 + t$, hence $\operatorname{ord}_{p^{2+t}}(2) = d p^t$ for every
$t \ge 0$, which is every instance for that $p$.
-/
@[category research open, AMS 11]
theorem conjecture2 (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : p.Prime) (hp_odd : p ≠ 2) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  sorry

#well_defined_obligations conjecture2
-- `p ^ k` is odd and positive, so `p ^ k - 1` is even.
attribute [well_defined by
  all_goals have ho : Odd p := hp.eq_two_or_odd'.resolve_left hp_odd
  all_goals first
    | exact Nat.one_le_pow _ _ hp.pos
    | exact even_iff_two_dvd.1 (Nat.Odd.sub_odd ho.pow odd_one)
  ] conjecture2

end OeisA2326
