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

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/Sendov.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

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
-- junk, benign: `f.natDegree` at `f = 0` is `0`, so `IsSendov 0` is `False`, as intended (the
-- zero polynomial has no degree `≥ 2`). (port: new failure. The dumped conditions were `f ≠ 0`
-- and `2 ≤ f.natDegree → map f ≠ 0`; with `f ≠ 0` as a condition, every `∀ f, IsSendov f → …`
-- would have to prove `∀ f, f ≠ 0`, which old's statements did with a `sorry`. Without it the
-- junk is reported here, once.)
@[well_defined by
  all_goals try
    (rw [Ne, Polynomial.map_eq_zero_iff (algebraMap ℂ ℂ).injective]; rintro rfl; simp at *)]
def Polynomial.IsSendov (f : ℂ[X]) : Prop :=
  2 ≤ f.natDegree ∧ (f.rootSet ℂ ⊆ Metric.closedBall 0 1)

-- tool: `benchmark.py triaged` matches a failing definition by its last name component, which
-- `Polynomial.IsSendov` does not have as declared; hence this second triage line.
open Sendov.Polynomial

-- junk, benign: `natDegree 0 = 0`, so `IsSendov 0` is `False`, as intended (see above).
#well_defined_obligations IsSendov

-- port: a helper for the well-definedness proofs of the statements (old: `sorry`).
/-- A complex polynomial of degree at least `2` is nonzero and its derivative has a root. -/
theorem natDegree_two_le_wd (f : ℂ[X]) (h : 2 ≤ f.natDegree) :
    f ≠ 0 ∧ f.map (algebraMap ℂ ℂ) ≠ 0 ∧ (derivative f).map (algebraMap ℂ ℂ) ≠ 0 ∧
      ((derivative f).rootSet ℂ).Nonempty := by
  have hf : f ≠ 0 := by rintro rfl; simp at h
  have hd : (derivative f).natDegree = f.natDegree - 1 := natDegree_derivative f
  have hd0 : derivative f ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd; omega
  have hinj := (algebraMap ℂ ℂ).injective
  refine ⟨hf, (Polynomial.map_ne_zero_iff hinj).2 hf, (Polynomial.map_ne_zero_iff hinj).2 hd0, ?_⟩
  obtain ⟨z, hz⟩ := Complex.exists_root (f := derivative f) (by
    rw [degree_eq_natDegree hd0]; exact_mod_cast (by omega : 0 < (derivative f).natDegree))
  exact ⟨z, (mem_rootSet_of_ne hd0).2 (by simpa using hz)⟩

/-- `SatisfiesSendovConjecture n` states that Sendov's conjecture is true for every polynomial of
degree `n`. -/
-- port: dropped a dummy `∀ (z : ℂ),` in the first dumped condition.
@[well_defined if [∀ (f : ℂ[X]), Sendov.Polynomial.IsSendov f → f.natDegree = n → map (algebraMap ℂ ℂ) f ≠ (0 : ℂ[X]),
    ∀ (f : ℂ[X]), Sendov.Polynomial.IsSendov f → f.natDegree = n → ∀ z ∈ f.rootSet ℂ, map (algebraMap ℂ ℂ) ((derivative : ℂ[X] → ℂ[X]) f) ≠ (0 : ℂ[X]),
    ∀ (f : ℂ[X]), Sendov.Polynomial.IsSendov f → f.natDegree = n → ∀ z ∈ f.rootSet ℂ, (rootSet (T := ℂ) ((derivative : ℂ[X] → ℂ[X]) f) ℂ).Nonempty]
  by all_goals try first
    | wd_conds
    | (rintro rfl; simp_all [Polynomial.IsSendov])]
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

#well_defined_obligations sendov_conjecture
-- port: proved (old: `sorry`): `IsSendov f` gives `2 ≤ natDegree f`, so `f ≠ 0` and `f'` has
-- degree `≥ 1`, hence a root over `ℂ`.
attribute [well_defined by
  all_goals
    intros
    have h := natDegree_two_le_wd _ ‹Polynomial.IsSendov _›.1
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  ] sendov_conjecture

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

#well_defined_obligations sendov_conjecture.variants.le_eight
-- port: proved (old: `sorry`): `IsSendov f` gives `2 ≤ natDegree f`, so `f ≠ 0` and `f'` has
-- degree `≥ 1`, hence a root over `ℂ`.
attribute [well_defined by
  all_goals
    intros
    have h := natDegree_two_le_wd _ ‹Polynomial.IsSendov _›.1
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  ] sendov_conjecture.variants.le_eight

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

#well_defined_obligations sendov_conjecture.variants.eventually_true
-- port: proved (old: `sorry`): `IsSendov f` gives `2 ≤ natDegree f`, so `f ≠ 0` and `f'` has
-- degree `≥ 1`, hence a root over `ℂ`.
attribute [well_defined by
  all_goals try wd_eventually
  wd_pointwise
  all_goals
    intros
    have h := natDegree_two_le_wd _ ‹Polynomial.IsSendov _›.1
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
  ] sendov_conjecture.variants.eventually_true

end Sendov
