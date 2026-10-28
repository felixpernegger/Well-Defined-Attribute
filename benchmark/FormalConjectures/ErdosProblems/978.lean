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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/978.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 978

*Reference:*
 - [erdosproblems.com/978](https://www.erdosproblems.com/978)
 - [Ho67] Hooley, C., On the power free values of polynomials. Mathematika (1967), 21--26.
 - [Br11] Browning, T. D., Power-free values of polynomials. Arch. Math. (Basel) (2011), 139--150.
 - [Er53] Erdős, P., Arithmetical properties of polynomials. J. London Math. Soc. (1953), 416--425.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/978.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Polynomial Set

namespace Erdos978

/-- Let `f ∈ ℤ[X]` be an irreducible polynomial with positive leading coefficient. Suppose that the
degree `k` of `f` is larger than `2` and is not equal to a power of `2`. Then the set of `n` such
that `f n` is `(k - 1)`-th power free is infinite, and this is proved in [Er53]. -/
@[category research solved, AMS 11]
theorem erdos_978.variants.sub_one {f : ℤ[X]} (hi : Irreducible f) (hd : 2 < f.natDegree)
    (hp : ∀ (x : ℕ), f.natDegree ≠ 2 ^ x) (hlc : 0 < f.leadingCoeff) :
    {n : ℕ | Powerfree (f.natDegree - 1) (f.eval (n : ℤ))}.Infinite := by
  sorry

#well_defined_obligations erdos_978.variants.sub_one
attribute [well_defined by
  exact Irreducible.ne_zero ‹_›
  ] erdos_978.variants.sub_one

/-- Let `f ∈ ℤ[X]` be an irreducible polynomial with positive leading coefficient. Suppose that the
degree `k` of `f` is larger than `2`, is not equal to a power of `2`, and `f n` has no fixed
`(k - 1)`-th power divisors other than `1`. Then the set of `n` such that `f n` is `(k - 1)`-th
power free has positive density, and this is proved in [Ho67]. -/
@[category research solved, AMS 11]
theorem erdos_978.parts.i {f : ℤ[X]} (hi : Irreducible f) (hd : 2 < f.natDegree)
    (hp2 : ∀ (x : ℕ), f.natDegree ≠ 2 ^ x) (hlc : 0 < f.leadingCoeff)
    (hp : ∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 1) ∣ f.eval (n : ℤ)) :
    HasPosDensity {n : ℕ | Powerfree (f.natDegree - 1) (f.eval (n : ℤ))} := by
  sorry

#well_defined_obligations erdos_978.parts.i
attribute [well_defined] erdos_978.parts.i

/-- If the degree `k` of `f` is larger than or equal to `9`, and `f n` has no fixed `(k - 2)`-th
power divisors other than `1`, then the set of `n` such that `f n` is `(k - 2)`-th power free has
infinitely many elements. This result is proved in [Br11]. -/
@[category research solved, AMS 11]
theorem erdos_978.variants.sub_two {f : ℤ[X]} (hi : Irreducible f) (hd : 9 ≤ f.natDegree)
    (hp : ∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)) :
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite := by
  sorry

#well_defined_obligations erdos_978.variants.sub_two
attribute [well_defined by
  exact Irreducible.ne_zero ‹_›
  ] erdos_978.variants.sub_two

/--
If $k > 3$ (and $k \neq 2^l$), then are there infinitely many $n$ for which $f(n)$ is
$(k-2)$-power-free?

This was disproved by the DeepMind prover agent.
-/
@[category research solved, AMS 11,
formal_proof using formal_conjectures at "https://github.com/mo271/formal-conjectures/blob/3b5d6ac2555cd63b83d418c29ff040876be9dee0/FormalConjectures/ErdosProblems/978.lean#L64"]
theorem erdos_978.variants.allow_fixed_divisors : answer(False) ↔
    ∀ {f : ℤ[X]}, Irreducible f → f.natDegree > 3 →
    (¬ ∃ l : ℕ, f.natDegree = 2 ^ l) → 0 < f.leadingCoeff →
    (¬ ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, (p : ℤ) ^ (f.natDegree - 1) ∣ f.eval (n : ℤ)) →
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite := by
  sorry

#well_defined_obligations erdos_978.variants.allow_fixed_divisors
attribute [well_defined by
  exact Irreducible.ne_zero ‹_›
  ] erdos_978.variants.allow_fixed_divisors

/--
If $k>3$ (and $k \neq 2^l$), and for all primes $p$ there exists $n$ such that $p^{k-2}\nmid f(n)$,
then are there infinitely many $n$ for which $f(n)$ is $(k-2)$-power-free?
-/
@[category research open, AMS 11]
theorem erdos_978.parts.ii : answer(sorry) ↔
    ∀ {f : ℤ[X]}, Irreducible f → f.natDegree > 3 →
    (¬ ∃ l : ℕ, f.natDegree = 2 ^ l) → 0 < f.leadingCoeff →
    (∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)) →
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite := by
  sorry

#well_defined_obligations erdos_978.parts.ii
attribute [well_defined by
  exact Irreducible.ne_zero ‹_›
  ] erdos_978.parts.ii

/-- Does `n ^ 4 + 2` represent infinitely many squarefree numbers? -/
@[category research open, AMS 11]
theorem erdos_978.parts.iii : answer(sorry) ↔ {n : ℕ | Squarefree (n ^ 4 + 2)}.Infinite := by
  sorry

#well_defined_obligations erdos_978.parts.iii
attribute [well_defined] erdos_978.parts.iii

end Erdos978
