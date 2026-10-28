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

-- port: ported from `Archive/benchmark/FormalConjectures/OEIS/239957.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Primitive roots of the form k² + 1

Every prime $p$ has a primitive root $0 < g < p$ of the form $k^2 + 1$, where $k$ is an integer.

Zhi-Wei Sun has offered a prize of RMB 2,000 for the first proof.

*References:*
- [A239957](https://oeis.org/A239957)
- Z.-W. Sun, "New observations on primitive roots modulo primes," arXiv:1405.0290 [math.NT], 2014.
-/

/-! Mirrored from `FormalConjectures/OEIS/239957.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/OEIS/RESULTS.md` for the triage. -/

namespace OeisA239957

/-- The predicate that $p$ has a primitive root $0 < g < p$ of the form $k^2 + 1$, where $k$ is an integer. -/
@[well_defined if [∀ (k : ℤ), k ^ (2 : ℕ) + (1 : ℤ) < (↑p : ℤ) → IsOfFinOrder (HPow.hPow (α := ZMod p) (↑k : ZMod p) (2 : ℕ) + (1 : ZMod p)),
    ∀ (k : ℤ), k ^ (2 : ℕ) + (1 : ℤ) < (↑p : ℤ) → (1 : ℕ) ≤ p]
  by all_goals try wd_conds]
def A (p : ℕ) : Prop :=
  ∃ k : ℤ, k ^ 2 + 1 < p ∧ orderOf (k ^ 2 + 1 : ZMod p) = p - 1

@[category test, AMS 11]
theorem a_2 : A 2 :=
  ⟨0, by norm_num, by norm_num⟩

/--
**Zhi-Wei Sun's Conjecture (A239957)**: Every prime $p$ has a primitive root $0 < g < p$ of the
form $k^2 + 1$, where $k$ is an integer.
-/
@[category research open, AMS 11]
theorem conjecture (p : ℕ) (hp : p.Prime) : A p := by
  sorry

#well_defined_obligations conjecture
-- `0 < k ^ 2 + 1 < p` is a unit modulo the prime `p`, hence of finite order.
attribute [well_defined by
  all_goals haveI := Fact.mk hp
  all_goals first
    | exact fun _ _ => hp.one_lt.le
    | (intro k hk
       refine IsUnit.isOfFinOrder (Ne.isUnit fun h0 => ?_)
       have h1 : (((k ^ 2 + 1 : ℤ)) : ZMod p) = 0 := by push_cast; exact h0
       rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
       have := Int.le_of_dvd (by positivity) h1
       omega)
  ] conjecture

end OeisA239957
