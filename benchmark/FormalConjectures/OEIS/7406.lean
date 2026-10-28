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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/7406.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Wolstenholme numbers

Wolstenholme numbers: numerator of $\sum_{k=1}^n \frac{1}{k^2}$.

*References:*
- [A007406](https://oeis.org/A007406)
-/

/-! Mirrored from `FormalConjectures/OEIS/7406.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/OEIS/89026.lean`, which the upstream file imports.

namespace OeisA89026

/-- $a(n) = n$ if $n$ is a prime, otherwise $a(n) = 1$. -/
@[well_defined]
def a (n : ℕ) : ℕ :=
  if n.Prime then n else 1

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := by decide

end OeisA89026

namespace OeisA7406

/-- Wolstenholme numbers: numerator of $\sum_{k=1}^n \frac{1}{k^2}$. -/
@[well_defined by
  all_goals simp only [Finset.mem_Icc]
  all_goals exact fun x hx => pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))]
def a (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2).num.natAbs

-- The summation index `k` is at least `1`.

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +native

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +native

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by decide +native

@[category test, AMS 11]
theorem a_3 : a 3 = 49 := by decide +native

@[category test, AMS 11]
theorem a_4 : a 4 = 205 := by decide +native

/--
Conjecture: for $n > 3$, $\gcd(n, a(n-1)) = \text{A089026}(n)$.
- Amiram Eldar and Thomas Ordowski, Jul 28 2019
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 3 < n) :
    Nat.gcd n (a (n - 1)) = OeisA89026.a n := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA7406
