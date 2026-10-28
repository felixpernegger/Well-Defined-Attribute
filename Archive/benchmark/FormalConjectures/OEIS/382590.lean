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
# Periodicity of $k$-th prime factors in coupled nonlinear recurrence $a(n)$

The sequence $a(n)$ is defined by $a(n) = a(n-1)b(n-2) + a(n-2)b(n-1)$
where $b(n) = a(n-1)b(n-2) - a(n-2)b(n-1)$, with $a(0) = b(0) = b(1) = 1$ and $a(1) = 2$.

*References:*
- [A382590](https://oeis.org/A382590)
- [mathoverflow/490330](https://mathoverflow.net/questions/490330): B. Morga, "Peculiar family of
  recurrence formula where for $n>1$ if you take the $n$-th prime factor of each term, you get an
  eventually periodic sequence", Mar. 31, 2025.
-/

/-! Mirrored from `FormalConjectures/OEIS/382590.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA382590


open Int

/--
Helper function for a, computing the pair $(a(n), b(n))$ such that:
$a(n) = a(n-1)b(n-2) + a(n-2)b(n-1)$
$b(n) = a(n-1)b(n-2) - a(n-2)b(n-1)$
-/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
@[well_defined]
def abPair : ℕ → ℤ × ℤ
| 0 => (1, 1)
| 1 => (2, 1)
| n + 2 =>
  let (a_n_plus_1, b_n_plus_1) := abPair (n + 1)
  let (a_n, b_n) := abPair n
  (a_n_plus_1 * b_n + a_n * b_n_plus_1, a_n_plus_1 * b_n - a_n * b_n_plus_1)

#well_defined_obligations abPair
prove_well_defined abPair

/--
The sequence defined by the mutual recurrence relations:
$a(n) = a(n-1)b(n-2) + a(n-2)b(n-1)$ and $b(n) = a(n-1)b(n-2) - a(n-2)b(n-1)$
starting with $a(0) = b(0) = b(1) = 1$ and $a(1) = 2$.
The terms are in $\mathbb{Z}$ due to negative values.
-/
@[well_defined for body]
def a (n : ℕ) : ℤ := (abPair n).fst

open Nat

/--
The $k$-th smallest distinct prime factor of an integer $n$ (where $k \ge 1$).
This is defined as the $k$-th element (0-indexed $k-1$) of the increasing list of
distinct prime factors of `n.natAbs`.
Returns 1 if n has fewer than k distinct prime factors or if n is 0, 1, or -1,
following the informal convention.
-/
@[well_defined for body]
def kthPrimeFactor (k : ℕ) (n : ℤ) : ℕ :=
  if h₀ : k = 0 then 1 else
  let L := (primeFactorsList n.natAbs).dedup
  if h_len : k - 1 ≥ L.length then 1 else
  L[k - 1]

-- `primeFactorsList` asks for `n.natAbs ≠ 0` once `k ≠ 0`.
well_defined_iff (k : ℕ) (n : ℤ) : kthPrimeFactor k n if k = 0 ∨ n ≠ 0 := by
  intro k n
  wd_unfold
  rw [Int.natAbs_ne_zero]
  constructor
  · rintro ⟨h, -⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    · exact Or.inr (h hk)
  · rintro (hk | hn)
    · exact ⟨fun h => absurd hk h, fun h => absurd hk h, fun h => absurd hk h,
        fun h => absurd hk h⟩
    · exact ⟨fun _ => hn, fun h => by omega, fun _ _ => hn, fun h _ => by omega⟩

@[category test, AMS 11]
lemma kthPrimeFactor_two_a_six : kthPrimeFactor 2 (a 6) = 5 := by decide +kernel

@[category test, AMS 11]
lemma kthPrimeFactor_two_a_seven : kthPrimeFactor 2 (a 7) = 7 := by decide +kernel


@[category test, AMS 11]
lemma a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
lemma a_1 : a 1 = 2 := by rfl

@[category test, AMS 11]
lemma a_2 : a 2 = 3 := by rfl

@[category test, AMS 11]
lemma a_3 : a 3 = 5 := by rfl

@[category test, AMS 11]
lemma a_4 : a 4 = 8 := by rfl


/--
Conjecture: For any $k > 1$, if you take the $k$-th prime factor of each term, you get an
eventually periodic sequence. - _Bryle Morga_, Mar 31 2025

Here the $k$-th prime factor of $a(n)$ is the $k$-th smallest distinct prime divisor of
$|a(n)|$; for example the second prime factors of $a(5) = 18$, $a(6) = 20$ and $a(7) = 896$
are $3$, $5$ and $7$.

This was proved by Terence Tao in a [MathOverflow answer](https://mathoverflow.net/a/490348),
using that $a(n)$ divides $a(n+3)$ for all $n$.
-/
@[category research solved, AMS 11]
theorem kthPrimeFactor_periodic : ∀ k : ℕ, k ≥ 2 → ∃ N₀ p : ℕ, p > 0 ∧
    ∀ n : ℕ, n ≥ N₀ → kthPrimeFactor k (a (n + p)) = kthPrimeFactor k (a n) := by
    sorry

-- junk, benign: `kthPrimeFactor k (a n)` needs `a n ≠ 0` (`primeFactorsList 0`); should some
-- `a n` be `0`, the junk `primeFactorsList 0 = []` gives the value `1` that the docstring of
-- `kthPrimeFactor` prescribes for `n = 0` (no `k`-th prime factor), so junk and intent coincide.
#well_defined_obligations kthPrimeFactor_periodic
prove_well_defined kthPrimeFactor_periodic

end OeisA382590
