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

-- port: ported from `Archive/benchmark/FormalConjectures/Paper/Gourevitch.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Gourevitch's series identity

*References:*
 - [About a New Kind of Ramanujan-Type Series](https://doi.org/10.1080/10586458.2003.10504518) by *Jesús Guillera*
 - [G2003] Guillera, Jesús. "About a new kind of Ramanujan-type series." Experimental Mathematics 12.4 (2003): 507-510.
 - [A2025] Au, Kam Cheong. "Wilf-Zeilberger seeds and non-trivial hypergeometric identities." Journal of Symbolic Computation 130 (2025): 102421. [arXiv:2312.14051](https://arxiv.org/abs/2312.14051)
-/

/-! Mirrored from `FormalConjectures/Paper/Gourevitch.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Paper/RESULTS.md` for the triage. -/

namespace Gourevitch


/-- The Gourevitch series identity:
The following identity holds:
$\sum_{n=0}^{\infty} \frac{1 + 14 n + 76 n^2 + 168 n^3}{2^{20 n}} \binom{2n}{n}^7 = \frac{32}{\pi^3}.$
This was originally conjectured in [G2003] by Guillera and proven in [A2025] by Au.
-/
@[category research solved, AMS 11 33]
theorem gourevitch_series_identity :
    ∑' n : ℕ, ((1 + 14 * n + 76 * n ^ 2 + 168 * n ^ 3) / (2 ^ (20 * n)) : ℝ)
      * Nat.centralBinom n ^ 7 = 32 / (Real.pi ^ 3) := by
  sorry

#well_defined_obligations gourevitch_series_identity
attribute [well_defined by
  -- Summable: `centralBinom n ≤ 4 ^ n`, so the terms are at most a cubic times `(1 / 64) ^ n`.
  all_goals first
    | positivity
    | (have hr : ‖(1 / 64 : ℝ)‖ < 1 := by norm_num
       have hs := (((summable_pow_mul_geometric_of_norm_lt_one 0 hr).add
         ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 14)).add
         ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left 76)).add
         ((summable_pow_mul_geometric_of_norm_lt_one 3 hr).mul_left 168)
       refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
       have hc : (Nat.centralBinom n : ℝ) ^ 7 ≤ ((4 : ℝ) ^ 7) ^ n := by
         rw [← pow_mul, mul_comm, pow_mul]
         gcongr
         exact_mod_cast Nat.centralBinom_le_four_pow n
       have h2 : (2 : ℝ) ^ (20 * n) = (2 ^ 20) ^ n := pow_mul _ _ _
       have h64 : ((4 : ℝ) ^ 7) ^ n / (2 ^ 20) ^ n = (1 / 64) ^ n := by
         rw [← div_pow]; norm_num
       set P : ℝ := 1 + 14 * (n : ℝ) + 76 * ↑n ^ 2 + 168 * ↑n ^ 3 with hP
       calc P / 2 ^ (20 * n) * ↑n.centralBinom ^ 7
           = P * (↑n.centralBinom ^ 7 / (2 ^ 20) ^ n) := by rw [h2]; ring
         _ ≤ P * (((4 : ℝ) ^ 7) ^ n / (2 ^ 20) ^ n) := by gcongr
         _ = _ := by rw [h64, hP]; simp; ring)
  ] gourevitch_series_identity

end Gourevitch
