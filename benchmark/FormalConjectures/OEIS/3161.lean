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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/3161.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false

/-!
# A binomial coefficient sum

A binomial coefficient sum:
$$a(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} \left( \binom{n}{k} - \binom{n}{k-1} \right)^3$$
where $\binom{n}{-1} = 0$.

*References:*
- [A003161](https://oeis.org/A003161)-/

/-! Mirrored from `FormalConjectures/OEIS/3161.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA3161

/-- A binomial coefficient sum:
$a(n) = \sum_{k=0}^{\lfloor n/2 \rfloor} (\binom{n}{k} - \binom{n}{k-1})^3$. -/
-- `n / 2` asks for `2 ∣ n`; the cubed differences are `≥ 0`, as `choose n` increases up to `n / 2`.
@[well_defined if [(2 : ℕ) ∣ n]
  by all_goals try first
    | wd_conds
    | (intro x hx
       refine ⟨fun hx0 => Nat.one_le_iff_ne_zero.2 hx0, ?_⟩
       have hx' : x ≤ n / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
       split_ifs with h0
       · simp only [sub_zero]; positivity
       · apply pow_nonneg
         rw [sub_nonneg]
         norm_cast
         have := Nat.choose_le_succ_of_lt_half_left (r := x - 1) (n := n) (by omega)
         rwa [Nat.sub_add_cancel (by omega)] at this)]
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    let diff : ℤ := (n.choose k : ℤ) - (if k = 0 then 0 else (n.choose (k - 1) : ℤ))
    (diff ^ 3).toNat

/-- Auxiliary sequence $b(n) = a(2n-1)$. -/
@[well_defined if [(1 : ℕ) ≤ (2 : ℕ) * n,
    (2 : ℕ) ∣ (2 : ℕ) * n - (1 : ℕ)]
  by all_goals try wd_conds]
def b (n : ℕ) : ℕ :=
  a (2 * n - 1)

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 36 := by rfl

/--
Let $b(n) = a(2n-1)$. Then the supercongruence $b(n p^k) \equiv b(n p^{k-1}) \pmod{p^{3k}}$
holds for positive integers $n$ and $k$ and all primes $p \ge 5$.
- Zhi-Wei Sun, Nov 16 2019-/
@[category research open, AMS 11]
theorem conjecture (n k p : ℕ) (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hp_ge : 5 ≤ p) :
    (b (n * p ^ k) : ℤ) ≡ (b (n * p ^ (k - 1)) : ℤ) [ZMOD (p : ℤ) ^ (3 * k)] := by
  sorry

-- junk, benign: `b m = a (2 m - 1)`, and `a n` sums over `k ≤ n / 2`, which truncates for the odd
-- `2 m - 1`; the docstring of `a` asks for `⌊n / 2⌋`, so the floor is the intended value. The rest
-- holds: `1 ≤ 2 m` for `m = n p ^ k > 0`, and the cubed differences are `≥ 0` (proved at `a`).
#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA3161
