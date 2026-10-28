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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/102371.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Conjectures associated with A102371

The sequence $a(n)$ is defined by the recurrence relation $a(1)=1$,
and for $n>1$, $a(n) = a(n-1) \operatorname{XOR} (a(n-1) + n)$.
The conjecture asks if $a(n) = 2^n - 1 - \operatorname{A105033}(n-1)$ for $n \ge 1$.

*References:*
- [A102371](https://oeis.org/A102371)
-/

/-! Mirrored from `FormalConjectures/OEIS/102371.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/OEIS/105033.lean`, which the upstream file imports.

namespace OeisA105033

open Nat
open Finset

/-- The primary defining sequence `a`.
`a n` is defined by the formula:
$$a(n) = n - \sum_{k \ge 0, 2^{k+1} \le n, n \equiv k \pmod{2^{k+1}}} 2^{k+1}$$ -/
@[well_defined by
  -- sorry: the sum is `≤ n`: if `k₁ < … < k_r` contribute, `n ≡ k_i (mod 2 ^ (k_i + 1))` forces
  -- `k_{i+1} ≥ k_i + 2 ^ (k_i + 1)`, so `n ≥ 2 ^ (k_r + 1) + k_r ≥` the sum (checked
  -- `n < 2 · 10⁵`).
  all_goals sorry]
def a (n : ℕ) : ℕ :=
  n - (range n).sum (fun k => if 2^(k+1) <= n ∧ n % 2^(k+1) = k then 2^(k+1) else 0)


/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

end OeisA105033

namespace OeisA102371

open Nat
open Int

/-- The primary defining sequence `a`.
$a(n)$ is defined by the recurrence relation $a(1)=1$, and for $n>1$,
$a(n) = a(n-1) \operatorname{XOR} (a(n-1) + n)$,
where $\operatorname{XOR}$ is the bitwise exclusive-or operator (`^^^`). -/
-- ported: recursive, so explicit conditions instead of `for body`, certified below.
def a : ℕ → ℕ
| 0 => 0
| 1 => 1
| (n' + 2) =>
  let anMinus1 := a (n' + 1)
  anMinus1 ^^^ (anMinus1 + (n' + 2))

#well_defined_obligations a
-- port: `a` is checked by its own `@[well_defined]` attribute; the old check was:
-- | prove_well_defined a

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 7 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 12 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 29 := by rfl

/--
Do we have $a(n) = 2^n - 1 - \operatorname{A105033}(n-1)$ for $n \ge 1$?

Note: The OEIS comment suggests $n-1$ which means this applies at least for $n \ge 1$,
as we assume $\operatorname{A105033}(\mathbb{N})$ is defined on $\mathbb{N}$.
We include the case $n=1$ which relies on $A105033(0)$, which is 0.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/oeis-a102371/blob/d80fba9/lean/OeisA102371FC.lean#L490-L497"]
theorem conjecture : answer(True) ↔ ∀ n : ℕ, 0 < n → a n = 2^n - 1 - OeisA105033.a (n - 1) := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined by
  all_goals
    have : n < 2 ^ n := Nat.lt_two_pow_self
    unfold OeisA105033.a
    exact (Nat.sub_le _ _).trans (by omega)
  ] conjecture

end OeisA102371
