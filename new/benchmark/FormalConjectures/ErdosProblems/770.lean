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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/770.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 770

*References:*
 - [erdosproblems.com/770](https://www.erdosproblems.com/770)
 - [Er49d] Erdös, P. "On the strong law of large numbers." Transactions of the American Mathematical
    Society 67.1 (1949): 51-56.
 - [Ma66] Matsuyama, Noboru. "On the strong law of large numbers." Tohoku Mathematical Journal,
    Second Series 18.3 (1966): 259-269.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/770.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Set ENat Filter

namespace Erdos770


/-- Let $h n$ be the minimal number such that $2 ^ n - 1, \dots, h(n) ^ n - 1$
are collectively coprime. -/
@[well_defined if [∀ (m : ℕ∞), (2 : ℕ∞) < m → ∀ x ∈ Finset.Icc (2 : ℕ) m.toNat, (1 : ℕ) ≤ x ^ n]
  by all_goals try wd_conds]
noncomputable def h (n : ℕ) : ℕ∞ := sInf {m | 2 < m ∧
  ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}

/-- `n + 1` is prime iff `h n = n + 1`. This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem Nat.Prime.h_eq_add_one {n : ℕ} (hn : 2 < n) : h n = n + 1 ↔ (n + 1).Prime := by
  sorry

-- junk, benign: as `erdos_770.variants.odd_h_unbounded`, `m.toNat` is junk at `m = ⊤`, but `⊤` is
-- never in the set defining `h n` (the `gcd` over `Icc 2 0 = ∅` is `0 ≠ 1`).
#well_defined_obligations Nat.Prime.h_eq_add_one
attribute [well_defined] Nat.Prime.h_eq_add_one

/-- For odd `n`, the values of `h n` form an unbounded set.
This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem erdos_770.variants.odd_h_unbounded : Unbounded (· ≤ ·) (ENat.toNat '' (h '' Odd)):= by
  sorry

-- junk, benign: in `h n = sInf {m : ℕ∞ | 2 < m ∧ …}`, `m.toNat` is junk at `m = ⊤`, but there the
-- `gcd` over `Icc 2 0 = ∅` is `0 ≠ 1`, so `⊤` is never in the set. `ENat.toNat (h n)` is junk `0`
-- for `h n = ⊤`, which does not change whether the image is unbounded.
#well_defined_obligations erdos_770.variants.odd_h_unbounded
attribute [well_defined] erdos_770.variants.odd_h_unbounded


/-- For every prime `p`, does the density of integers with `h n = p` exist? -/
@[category research open, AMS 11]
theorem erdos_770.parts.i : answer(sorry) ↔ ∀ p : ℕ, p.Prime → ∃ a, HasDensity {n | h n = p} a := by
  sorry

#well_defined_obligations erdos_770.parts.i
attribute [well_defined] erdos_770.parts.i

/-- Does `liminf h n = ∞`? -/
@[category research open, AMS 11]
theorem erdos_770.parts.ii : answer(sorry) ↔ liminf h atTop = ⊤ := by
  sorry

#well_defined_obligations erdos_770.parts.ii
attribute [well_defined] erdos_770.parts.ii

/-- Is it true that if `p` is the greatest prime such that `p - 1 ∣ n` and `p > n ^ ε`, then
`h n = p`? -/
@[category research open, AMS 11]
theorem erdos_770.parts.iii : answer(sorry) ↔ ∀ ε > 0, ∀ᶠ n in atTop,
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    p > (n : ℝ) ^ (ε : ℝ) → h n = p := by
  sorry

-- junk, benign: `sSup {m | m.Prime ∧ m - 1 ∣ n}` is unbounded (junk) only at `n = 0`, excluded by
-- `∀ᶠ n in atTop`; `h n` as `erdos_770.variants.odd_h_unbounded`.
#well_defined_obligations erdos_770.parts.iii
attribute [well_defined] erdos_770.parts.iii

/-- It is probably true that `h n = 3` for infinitely many `n`. -/
@[category research open, AMS 11]
theorem erdos_770.variants.three : {n | h n = 3}.Infinite := by
  sorry

-- junk, benign: as `erdos_770.variants.odd_h_unbounded`, `⊤` is never in the set defining `h n`.
#well_defined_obligations erdos_770.variants.three
attribute [well_defined] erdos_770.variants.three

end Erdos770
