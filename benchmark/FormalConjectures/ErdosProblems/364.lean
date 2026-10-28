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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/364.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 364

*Reference:* [erdosproblems.com/364](https://www.erdosproblems.com/364)
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/364.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Nat

namespace Erdos364

/-- There is no consecutive triple of powerful numbers. -/
@[category research open, AMS 11]
theorem erdos_364 :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  sorry

#well_defined_obligations erdos_364
attribute [well_defined] erdos_364

/--
Erdős [Er76d] conjectured a stronger statement: if $n_k$ is the $k$th powerful number,
then $n_{k+2} - n_k > n_k^c$ for some constant $c > 0$.

[Er76d] Erdős, P., Problems and results on number theoretic properties of consecutive integers and related questions. Proceedings of the Fifth Manitoba Conference on Numerical Mathematics (Univ. Manitoba, Winnipeg, Man., 1975) (1976), 25-44.
-/
@[category research open, AMS 11]
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  sorry

#well_defined_obligations erdos_364.variants.strong
attribute [well_defined by
  all_goals
    have hinf : (Set.ofPred Powerful).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n ^ 2)
        (Nat.pow_left_injective (by decide)) fun n => by
          simp only [Set.mem_ofPred_eq]
          intro p hp
          exact pow_dvd_pow_of_dvd ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
            (Nat.dvd_of_mem_primeFactors hp)) 2
    rw [hinf.encard_eq]
    exact ENat.natCast_lt_top _
  ] erdos_364.variants.strong

/--
There is no quadruple of powerful numbers, since at least one of the four numbers must be
$2 \pmod{4}$, which cannot be powerful (since $2$ divides it, but $2^2$ does not).
-/
@[category textbook, AMS 11]
theorem erdos_364.variants.weak :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ∧ Powerful (n + 3) := by
  intro h
  obtain ⟨n, hn⟩ := h
  have h2mod4 : n % 4 = 2 ∨ (n + 1) % 4 = 2 ∨ (n + 2) % 4 = 2 ∨ (n + 3) % 4 = 2 := by omega
  rcases h2mod4 with (_|_|_|_) <;>
  simp_all [not_full_of_prime_mod_prime_sq _ 1 (Nat.prime_two)]

#well_defined_obligations erdos_364.variants.weak
attribute [well_defined] erdos_364.variants.weak

end Erdos364
