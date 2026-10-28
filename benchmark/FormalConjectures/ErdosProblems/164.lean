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

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/164.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 164

*References:*
- [erdosproblems.com/164](https://www.erdosproblems.com/164)
- [Er76g] Erdős, P., *Problems and results on combinatorial number theory. II*. J. Indian Math. Soc.
  (N.S.) (1976), 285-298.
- [Er86] Erdős, P., *Problémes et résultats en théorie des nombres*. (1986).
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference "Paul
  Erdős and his mathematics", Budapest, July 1999 (1999).
- [ABLLPSTT26] B. Alexeev, K. Barreto, Y. Li, J. D. Lichtman, L. Price, J. I. Shah, Q. Tang, and
  T. Tao, *Primitive sets and Von Mangoldt Chains: Erdős problem #1196 and beyond*.
  arXiv:2605.00301 (2026).
- [Er35] Erdős, Paul, *Note on Sequences of Integers No One of Which is Divisible By Any Other*.
  J. London Math. Soc. (1935), 126-128.
- [Li23] Lichtman, J. D., *A proof of the Erdős primitive set conjecture*. arXiv:2202.02384 (2023).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/164.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/ErdosProblems/1196.lean`, which the upstream file imports.

namespace Erdos1196

open scoped Asymptotics

-- TODO(Paul-Lez): add this to ForMathlib. I suspect this is the right generalisation from the natural number case?
/-- A set is primitive if no non-associated elements of the set divide each other. -/
@[well_defined]
def IsPrimitive {M : Type*} [CommMonoid M] (A : Set M) : Prop :=
  ∀ᵉ (x ∈ A) (y ∈ A), x ∣ y → Associated x y

/--
Is it true that, for any $x$, if $A\subset [x,\infty)$ is a primitive set of integers (so that no distinct elements of $A$ divide each other) then$$\sum_{a\in A}\frac{1}{a\log a}&#60; 1+o(1),$$where the $o(1)$ term $\to 0$ as $x\to \infty$?
--/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/math-inc/Erdos1196/blob/02fba13be7487cc51315f68d8fa7ef277633d3c8/PrimitiveSetsAboveX/FormalConjecturesErdos1196.lean"]
theorem erdos_1196 :
    answer(True) ↔ ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧ ∀ x > (0 : ℕ), ∀ A ⊆ Set.Ici x, IsPrimitive A →
       ∑' (a : A), (1 / ((a.val : ℝ).log * a)) < 1 + o x  := by
  sorry

end Erdos1196

namespace Erdos164

/--
A set $A\subset \mathbb{N}$ is primitive if no member of $A$ divides another. Is the sum
$$\sum_{n\in A}\frac{1}{n\log n}$$
maximised over all primitive sets when $A$ is the set of primes?

Erdős [Er35] proved that this sum always converges for a primitive set. Lichtman [Li23] proved
that the answer is yes. An alternative, simpler, proof is given by Alexeev, Barreto, Li, Lichtman,
Price, Shah, Tang, and Tao [ABLLPSTT26].
-/
@[category research solved, AMS 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1d7b3f00780b85ed0462e79a1cd5650ee9055655/src/v4.29.1/ErdosProblems/Erdos164.lean"]
theorem erdos_164 : answer(True) ↔
    ∀ A : Set ℕ, (∀ a ∈ A, 2 ≤ a) → Erdos1196.IsPrimitive A →
      (∑' a : A, 1 / ((a : ℕ) * Real.log (a : ℕ))) ≤
        ∑' p : {p : ℕ | p.Prime}, 1 / ((p : ℕ) * Real.log (p : ℕ)) := by
  sorry

#well_defined_obligations erdos_164
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | (have h2 : (2 : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast ‹∀ a ∈ A, 2 ≤ a› a a.2
       first | linarith | exact (mul_pos (by linarith) (Real.log_pos (by linarith))).ne')
    | (have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (show Nat.Prime p from p.2).two_le
       first | linarith | exact (mul_pos (by linarith) (Real.log_pos (by linarith))).ne')
    -- sorry: Erdős [Er35]: `∑ 1 / (a log a)` converges over every primitive set (the primes too).
    | sorry
  ] erdos_164

end Erdos164
