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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/110566.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# $a(n) = \operatorname{lcm}\{1,2,\dots,n\}/\operatorname{denom}(H(n))$

*References:*
- [A110566](https://oeis.org/A110566)
-/

/-! Mirrored from `FormalConjectures/OEIS/110566.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA110566

open Nat Finset Rat

/-- The denominator of $H_n$ divides $\operatorname{lcm}(1, …, n)$. -/
theorem harmonic_den_dvd_lcm : ∀ n, (harmonic n).den ∣ (Icc 1 n).lcm id
  | 0 => by simp
  | n + 1 => by
    rw [harmonic_succ, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.lcm_insert]
    refine (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd ((harmonic_den_dvd_lcm n).trans (_root_.dvd_lcm_right _ _)) ?_)
    rw [Rat.inv_natCast_den, if_neg (by omega)]
    exact _root_.dvd_lcm_left _ _

/--
The primary defining sequence `a`.
$a(n) = \frac{\operatorname{lcm}_{k=1}^n k}{\operatorname{den}(H_n)}$
-/
-- `harmonic_den_dvd_lcm`.
@[well_defined by all_goals first | exact harmonic_den_dvd_lcm n | exact (harmonic n).den_ne_zero]
def a (n : ℕ) : ℕ :=
  (Icc 1 n).lcm id / (harmonic n).den

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by simp [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  simp [a]
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  simp [a]
  norm_num
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by
  simp [a]
  norm_num
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  simp [a]
  norm_num
  decide

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by
  simp [a]
  norm_num
  decide


/--
It is conjectured that every odd number occurs in this sequence.
-/
@[category research open, AMS 11]
theorem conjecture :
  ∀ m : ℕ, Odd m → ∃ n > 0, a n = m := by
  sorry

#well_defined_obligations conjecture
attribute [well_defined] conjecture

end OeisA110566
