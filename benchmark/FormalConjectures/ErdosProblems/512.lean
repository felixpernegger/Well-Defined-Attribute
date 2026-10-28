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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/512.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 512

*References:*
- [erdosproblems.com/512](https://www.erdosproblems.com/512)
- [Er61] Erdős, Paul, *Some unsolved problems*. Magyar Tud. Akad. Mat. Kutató Int. Közl.
  (1961), 221-254.
- [Ko81] Konyagin, S. V., *On the Littlewood problem*. Izv. Akad. Nauk SSSR Ser. Mat. (1981),
  243-265, 463.
- [MPS81] McGehee, O. Carruth and Pigno, Louis and Smith, Brent, *Hardy's inequality and the
  $L^1$ norm of exponential sums*. Ann. of Math. (2) (1981), 613-618.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/512.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open scoped ExponentialSum

namespace Erdos512

/--
Is it true that, if $A\subset \mathbb{Z}$ is a finite set of size $N$, then
$$\int_0^1 \left\lvert \sum_{n\in A}e(n\theta)\right\rvert \mathrm{d}\theta \gg \log N,$$
where $e(x)=e^{2\pi ix }$?

Littlewood's conjecture, proved independently by Konyagin [Ko81] and McGehee, Pigno, and
Smith [MPS81].
-/
@[category research solved, AMS 11 42, formal_proof using lean4 at "https://github.com/Jayyhk/erdos-lean/blob/f8a51976fd2e66a52b4928c109fb9ae877a1a507/problems/512/Erdos512.lean"]
theorem erdos_512 : answer(True) ↔
    ∃ c > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℤ), A.card = N →
      c * Real.log N ≤ ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ A, e (n * θ)‖ := by
  sorry

-- junk, benign: `log N` at `N = 0` (`A = ∅`) is `0`, so the bound is `0 ≤ ∫ …`, true; the intended
-- `log 0 = -∞` would make it just as trivial.
#well_defined_obligations erdos_512
attribute [well_defined by
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try
    have hc : Continuous fun θ : ℝ => ‖∑ n ∈ A, e (n * θ)‖ := by unfold additiveChar; fun_prop
    first
      | exact hc.aestronglyMeasurable
      | exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).2
  ] erdos_512

end Erdos512
