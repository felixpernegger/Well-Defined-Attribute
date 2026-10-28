/-
Copyright 2025 The Formal Conjectures Authors.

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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/LittlewoodConjecture.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Littlewood conjectures

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Littlewood_conjecture)
- [Bernard de Mathan and Olivier Teulié, *Problèmes diophantiens simultanés*](https://doi.org/10.1007/s00605-003-0199-y)
-/

/-! Mirrored from `FormalConjectures/Wikipedia/LittlewoodConjecture.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open Filter

-- TODO(mercuris): This is a norm on ℝ/ℤ, show this?

namespace LittlewoodConjecture


/--
For any two real numbers $\alpha$ and $\beta$,
$$
  \liminf_{n\to\infty} n\||n\alpha\||\||n\beta\|| = 0
$$
where $\||x\|| := \min(|x - \lfloor x \rfloor|, |x - \lceil x \rceil|)$ is the distance
to the nearest integer.
-/
@[category research open, AMS 11]
theorem littlewood_conjecture (α β : ℝ) :
    atTop.liminf (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0 := by
  sorry

#well_defined_obligations littlewood_conjecture
attribute [well_defined by
  all_goals first
    | exact Filter.isBoundedUnder_of ⟨0, fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (distToNearestInt_nonneg _)) (distToNearestInt_nonneg _)⟩
    -- sorry: Dirichlet's approximation theorem, `n ‖nα‖ ≤ 1` for infinitely many `n`, so the
    -- product is frequently `≤ 1 / 2`.
    | sorry
  ] littlewood_conjecture

/--
For real number $\alpha$ and prime $p$,
$$
  \liminf\_{n \to\infty} n |n|\_{p}\||n\alpha\|| = 0
$$
where $\||x\|| := \min(|x - \lfloor x \rfloor|, |x - \lceil x \rceil|)$ is the distance
to the nearest integer, and $|x|\_{p}$ is the $p$-adic norm.
-/
@[category research open, AMS 11]
theorem padic_littlewood_conjecture (α : ℝ) (p : ℕ) (hp : p.Prime) :
    atTop.liminf (fun (n : ℕ) ↦ n * padicNorm p n * distToNearestInt (n * α)) = 0 := by
  sorry

#well_defined_obligations padic_littlewood_conjecture
attribute [well_defined by
  all_goals first
    | exact Filter.isBoundedUnder_of ⟨0, fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by exact_mod_cast padicNorm.nonneg _)) (distToNearestInt_nonneg _)⟩
    -- sorry: along `n = p ^ k` the product is `‖p ^ k α‖ ≤ 1 / 2`, so it is frequently bounded.
    | sorry
  ] padic_littlewood_conjecture

end LittlewoodConjecture
