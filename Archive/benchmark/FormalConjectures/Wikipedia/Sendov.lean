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
import WellDefinedOldBenchmark

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Sendov's conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Sendov%27s_conjecture)
- Lech Mazur, *A Computer-Assisted Proof of Sendov's Conjecture*,
  [ProofAtlas, August 5, 2026](https://www.proofatlas.ai/papers/sendov-conjecture/SENDOV_CONJECTURE_PROOF_AUGUST_5_2026.pdf).
- Terence Tao, [*A digestion of the proof of Sendov's conjecture*](https://terrytao.wordpress.com/2026/08/12/a-digestion-of-the-proof-of-sendovs-conjecture/).
- [Tao's Lean formalization of the digested proof](https://github.com/teorth/sendov).

Tags: Sendov Conjecture, Ilieff's Conjecture.

-/

/-! Mirrored from `FormalConjectures/Wikipedia/Sendov.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

open Polynomial

namespace Sendov

open Sendov

/-- The predicate that a polynomial satisfies the hypotheses of Sendov's conjecture.

`f.IsSendov` holds if `f` has degree at least 2 and all roots of `f` lie in the unit disc
of the complex plane. -/
@[well_defined for body]
def Polynomial.IsSendov (f : ℂ[X]) : Prop :=
  2 ≤ f.natDegree ∧ (f.rootSet ℂ ⊆ Metric.closedBall 0 1)

/-- `SatisfiesSendovConjecture n` states that Sendov's conjecture is true for every polynomial of
degree `n`. -/
@[well_defined for body]
def Nat.SatisfiesSendovConjecture (n : ℕ) : Prop :=
  ∀ (f : ℂ[X]), f.IsSendov → f.natDegree = n →
    ∀ z, z ∈ f.rootSet ℂ → Metric.infDist z (f.derivative.rootSet ℂ) ≤ 1

/-- **Sendov's conjecture** states that for a polynomial
$$f(z)=(z-r_{1})\cdots (z-r_{n}),\qquad (n\geq 2)$$
with all roots $r_1, ..., r_n$ inside the closed unit disk $|z| ≤ 1$, each of the $n$ roots is at a
distance no more than $1$ from at least one critical point. -/
@[category research solved, AMS 12 30 52,
  formal_proof using lean4 at
    "https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Conjecture.lean#L156-L167"]
theorem sendov_conjecture (n : ℕ) (hn : 2 ≤ n) : n.SatisfiesSendovConjecture := by
  sorry

-- junk, self-refuting: `IsSendov.WellDefinedAt f` contains `f ≠ 0` (from `natDegree`), so the
-- obligation includes the false `∀ f, f ≠ 0`; but `natDegree 0 = 0` falsifies `2 ≤ f.natDegree`
-- in `IsSendov`, which excludes `f = 0` as intended. The other conjuncts hold (`f'` has a root
-- over `ℂ`). The old `all_goals sorry` here closed the false conjunct too.
#well_defined_obligations sendov_conjecture
prove_well_defined sendov_conjecture

/-- **Sendov's conjecture** states that for a polynomial
$$f(z)=(z-r_{1})\cdots (z-r_{n}),\qquad (n\geq 2)$$
with all roots $r_1, ..., r_n$ inside the closed unit disk $|z| ≤ 1$, each of the $n$ roots is at a
distance no more than $1$ from at least one critical point.

It has been shown that Sendov's conjecture holds when the degree $n$ is at most $8$.
-/
@[category research solved, AMS 12 30 52]
theorem sendov_conjecture.variants.le_eight (n : ℕ) (hn : n ∈ Set.Icc 2 8) :
    n.SatisfiesSendovConjecture := by
  sorry

-- junk, self-refuting: `IsSendov.WellDefinedAt f` contains `f ≠ 0` (from `natDegree`), so the
-- obligation includes the false `∀ f, f ≠ 0`; but `natDegree 0 = 0` falsifies `2 ≤ f.natDegree`
-- in `IsSendov`, which excludes `f = 0` as intended. The other conjuncts hold (`f'` has a root
-- over `ℂ`). The old `all_goals sorry` here closed the false conjunct too.
#well_defined_obligations sendov_conjecture.variants.le_eight
prove_well_defined sendov_conjecture.variants.le_eight

/-- **Sendov's conjecture** states that for a polynomial
$$f(z)=(z-r_{1})\cdots (z-r_{n}),\qquad (n\geq 2)$$
with all roots $r_1, ..., r_n$ inside the closed unit disk $|z| ≤ 1$, each of the $n$ roots is at a
distance no more than $1$ from at least one critical point.

It has been shown that Sendov's conjecture holds for polynomials of sufficiently large degree.
-/
@[category research solved, AMS 12 30 52]
theorem sendov_conjecture.variants.eventually_true :
    ∀ᶠ (n : ℕ) in Filter.atTop, n.SatisfiesSendovConjecture := by
  sorry

-- junk, self-refuting: `IsSendov.WellDefinedAt f` contains `f ≠ 0` (from `natDegree`), so the
-- obligation includes the false `∀ f, f ≠ 0`; but `natDegree 0 = 0` falsifies `2 ≤ f.natDegree`
-- in `IsSendov`, which excludes `f = 0` as intended. The other conjuncts hold (`f'` has a root
-- over `ℂ`). The old `all_goals sorry` here closed the false conjunct too.
#well_defined_obligations sendov_conjecture.variants.eventually_true
prove_well_defined sendov_conjecture.variants.eventually_true

end Sendov
