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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/770.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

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
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Set ENat Filter

namespace Erdos770


-- junk, benign: `m.toNat` is junk at `m = ⊤`, but `⊤` is never in the set defining `h n` (the
-- `gcd` over `Icc 2 0 = ∅` is `0 ≠ 1`) (old: reported at every statement using `h`).
-- port: the dumped condition `1 ≤ x ^ n` for `x ∈ Icc 2 m.toNat` dropped: it is true (`x ≥ 2`),
-- proved here.
/-- Let $h n$ be the minimal number such that $2 ^ n - 1, \dots, h(n) ^ n - 1$
are collectively coprime. -/
@[well_defined by
  all_goals try (intro x hx; apply Nat.one_le_pow; simp at hx; omega)]
noncomputable def h (n : ℕ) : ℕ∞ := sInf {m | 2 < m ∧
  ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}

/-- `n + 1` is prime iff `h n = n + 1`. This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem Nat.Prime.h_eq_add_one {n : ℕ} (hn : 2 < n) : h n = n + 1 ↔ (n + 1).Prime := by
  sorry

-- port: passes in new; old: `junk, benign` through `h`, whose junk is now reported (and triaged)
-- at `h` itself.
#well_defined_obligations Nat.Prime.h_eq_add_one
attribute [well_defined] Nat.Prime.h_eq_add_one

/-- For odd `n`, the values of `h n` form an unbounded set.
This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem erdos_770.variants.odd_h_unbounded : Unbounded (· ≤ ·) (ENat.toNat '' (h '' Odd)):= by
  sorry

-- junk, benign: `ENat.toNat (h n)` is junk `0` for `h n = ⊤`, which does not change whether the
-- image is unbounded. (port: the junk of `m.toNat` inside `h` is reported at `h`.)
#well_defined_obligations erdos_770.variants.odd_h_unbounded
attribute [well_defined] erdos_770.variants.odd_h_unbounded


/-- For every prime `p`, does the density of integers with `h n = p` exist? -/
@[category research open, AMS 11]
theorem erdos_770.parts.i : answer(sorry) ↔ ∀ p : ℕ, p.Prime → ∃ a, HasDensity {n | h n = p} a := by
  sorry

-- port: passes in new; old failed (untriaged, asymptotic) only through the junk of `h`, now
-- reported at `h` itself.
#well_defined_obligations erdos_770.parts.i
attribute [well_defined] erdos_770.parts.i

/-- Does `liminf h n = ∞`? -/
@[category research open, AMS 11]
theorem erdos_770.parts.ii : answer(sorry) ↔ liminf h atTop = ⊤ := by
  sorry

-- port: passes in new; old failed (untriaged, asymptotic) only through the junk of `h`, now
-- reported at `h` itself.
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
-- `∀ᶠ n in atTop`. (port: the junk of `h n` is reported at `h`.)
#well_defined_obligations erdos_770.parts.iii
attribute [well_defined by all_goals try wd_eventually] erdos_770.parts.iii

/-- It is probably true that `h n = 3` for infinitely many `n`. -/
@[category research open, AMS 11]
theorem erdos_770.variants.three : {n | h n = 3}.Infinite := by
  sorry

-- port: passes in new; old: `junk, benign` through `h`, whose junk is now reported (and triaged)
-- at `h` itself.
#well_defined_obligations erdos_770.variants.three
attribute [well_defined] erdos_770.variants.three

end Erdos770
