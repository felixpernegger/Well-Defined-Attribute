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

-- port: ported from `old/benchmark/FormalConjectures/ErdosProblems/283.lean` by `old/scripts/benchmark.py port`; see `new/benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 283

*References:*
- [erdosproblems.com/283](https://www.erdosproblems.com/283)
- [Al19] Alekseyev, Max A., On partitions into squares of distinct integers whose
reciprocals sum to 1. (2019), 213--221.
- [Ca60] Cassels, J. W. S., On the representation of integers as the sums of distinct summands taken from a fixed set. Acta Sci. Math. (Szeged) (1960), 111-124.
- [Gr63] Graham, R. L., A theorem on partitions. J. Austral. Math. Soc. (1963), 435-441.
- [vD25] W. van Doorn, Partitions with prescribed sum of rationals: asymptotic bounds. arXiv:2502.02200 (2025).
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/283.lean` (formal-conjectures) by
`old/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`old/benchmark/README.md` for the source and the markers, and
`old/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Filter Polynomial Finset

namespace Erdos283

/--
Given a polynomial `p` with rational coefficients, the predicate that if `p` takes integer values
at all integers, the leading coefficient is positive and there exists no $d≥2$ with $d ∣ p(n)$ for
all $n≥1$, then for all sufficiently large $m$, there exist integers $1≤n_1<\dots < n_k$ such that
$$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$$ and $$m=p(n_1)+\cdots+p(n_k)$$?
-/
@[well_defined if [(∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p ≠ (0 : ℚ[X]),
    (∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p.leadingCoeff > (0 : ℚ) → (¬∃ d ≥ (2 : ℤ), ∀ n ≥ (1 : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = HMul.hMul (α := ℚ) (↑d : ℚ) (↑z : ℚ)) → ∀ (m : ℤ), ∀ k ≥ (1 : ℕ), ∀ (n : Fin (k + (1 : ℕ)) → ℤ), nat_lit 0 < k + (1 : ℕ),
    (∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p.leadingCoeff > (0 : ℚ) → (¬∃ d ≥ (2 : ℤ), ∀ n ≥ (1 : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = HMul.hMul (α := ℚ) (↑d : ℚ) (↑z : ℚ)) → ∀ (m : ℤ), ∀ k ≥ (1 : ℕ), ∀ (n : Fin (k + (1 : ℕ)) → ℤ), (0 : ℤ) = n (0 : Fin (k + (1 : ℕ))) → StrictMono n → nat_lit 1 < k + (1 : ℕ),
    (∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p.leadingCoeff > (0 : ℚ) → (¬∃ d ≥ (2 : ℤ), ∀ n ≥ (1 : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = HMul.hMul (α := ℚ) (↑d : ℚ) (↑z : ℚ)) → ∀ (m : ℤ), ∀ k ≥ (1 : ℕ), ∀ (n : Fin (k + (1 : ℕ)) → ℤ), (0 : ℤ) = n (0 : Fin (k + (1 : ℕ))) → StrictMono n → ∀ (x : Fin (k + (1 : ℕ))), nat_lit 1 < k + (1 : ℕ),
    (∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p.leadingCoeff > (0 : ℚ) → (¬∃ d ≥ (2 : ℤ), ∀ n ≥ (1 : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = HMul.hMul (α := ℚ) (↑d : ℚ) (↑z : ℚ)) → ∀ (m : ℤ), ∀ k ≥ (1 : ℕ), ∀ (n : Fin (k + (1 : ℕ)) → ℤ), (0 : ℤ) = n (0 : Fin (k + (1 : ℕ))) → StrictMono n → ∀ x ∈ Icc (1 : Fin (k + (1 : ℕ))) (Fin.last k), (↑(n x) : ℚ) ≠ (0 : ℚ),
    (∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p.leadingCoeff > (0 : ℚ) → (¬∃ d ≥ (2 : ℤ), ∀ n ≥ (1 : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = HMul.hMul (α := ℚ) (↑d : ℚ) (↑z : ℚ)) → ∀ (m : ℤ), ∀ k ≥ (1 : ℕ), ∀ (n : Fin (k + (1 : ℕ)) → ℤ), (0 : ℤ) = n (0 : Fin (k + (1 : ℕ))) → StrictMono n → (1 : ℚ) = ∑ i ∈ Icc (1 : Fin (k + (1 : ℕ))) (Fin.last k), (1 : ℚ) / (↑(n i) : ℚ) → nat_lit 1 < k + (1 : ℕ),
    (∀ (n : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = (↑z : ℚ)) → p.leadingCoeff > (0 : ℚ) → (¬∃ d ≥ (2 : ℤ), ∀ n ≥ (1 : ℤ), ∃ (z : ℤ), eval (↑n : ℚ) p = HMul.hMul (α := ℚ) (↑d : ℚ) (↑z : ℚ)) → ∀ (m : ℤ), ∀ k ≥ (1 : ℕ), ∀ (n : Fin (k + (1 : ℕ)) → ℤ), (0 : ℤ) = n (0 : Fin (k + (1 : ℕ))) → StrictMono n → (1 : ℚ) = ∑ i ∈ Icc (1 : Fin (k + (1 : ℕ))) (Fin.last k), (1 : ℚ) / (↑(n i) : ℚ) → ∀ (x : Fin (k + (1 : ℕ))), nat_lit 1 < k + (1 : ℕ)]
  by all_goals try wd_conds]
def Condition (p : ℚ[X]) : Prop :=
  (∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z) → p.leadingCoeff > 0 →
  ¬ (∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z) →
  ∀ᶠ (m : ℤ) in atTop, ∃ k ≥ 1, ∃ n : Fin (k + 1) → ℤ, 0 = n 0 ∧ StrictMono n ∧
  1 = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) ∧
  (m : ℚ) = ∑ i ∈ Finset.Icc 1 (Fin.last k), p.eval (n i : ℚ)

/--
Let $p\colon \mathbb{Z} \rightarrow \mathbb{Z}$ be a polynomial (with rational coefficients,
taking integer values at all integers) whose leading coefficient is positive and such that there
exists no $d≥2$ with $d ∣ p(n)$ for all $n≥1$. Is it true that,
for all sufficiently large $m$, there exist integers $1≤n_1<\dots < n_k$ such that
$$1=\frac{1}{n_1}+\cdots+\frac{1}{n_k}$$
and
$$m=p(n_1)+\cdots+p(n_k)$$?

GPT 5.5 Pro (prompted by Price) has given a proof that the answer is yes, for the stronger version
with $1$ replaced by any rational $\alpha>0$.

This was formalized in Lean by Ammanamanchi using Opus 4.6 and GPT 5.5 Pro.
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at "https://github.com/Shashi456/erdos-formalizations/blob/286f856aa3fc08957b80950fd18a45aab8d045ea/Erdos/P283/Proof_flat.lean#L9738-L9746"]
theorem erdos_283 : answer(True) ↔ ∀ p : ℚ[X], Condition p := by
  sorry

-- junk, self-refuting: `p = 0` passes the integrality hypothesis but has `leadingCoeff = 0`, so
-- `p.leadingCoeff > 0` fails. The other conditions hold (`k ≥ 1` makes `1 : Fin (k + 1)` a
-- literal `1`; `n 0 = 0` and `StrictMono n` give `n i > 0` for `i ≥ 1`).
#well_defined_obligations erdos_283
attribute [well_defined by
  all_goals try wd_split
  all_goals try first
    | (norm_num; omega) | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  ] erdos_283

/--
Graham [Gr63] has proved this when $p(x)=x$.
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.graham : Condition X := by
  sorry

-- self-guarding: `p.leadingCoeff` needs `p ≠ 0`, which follows from `p.leadingCoeff > 0` in the
-- same chain of hypotheses. The other conditions (`k ≥ 1` for the `Fin` numerals, `n i ≠ 0` from
-- `n 0 = 0` and `StrictMono n`) hold.
#well_defined_obligations erdos_283.variants.graham
attribute [well_defined] erdos_283.variants.graham

/--
Graham also conjectures that this remains true with $1$ replaced by an arbitrary rational $\alpha>0$
(provided $m$ is taken sufficiently large depending on $\alpha$).
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.graham_alpha :
  ∀ (p : ℚ[X]) (α : ℚ),
    (∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z) →
    0 < p.leadingCoeff →
    (¬ ∃ (d : ℤ), d ≥ 2 ∧ ∀ (n : ℤ), n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z) →
    α > 0 →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
        (∑ n ∈ S, (1 / (n : ℚ))) = α ∧
        (∑ n ∈ S, p.eval (n : ℚ)) = (m : ℚ) := by
  sorry

#well_defined_obligations erdos_283.variants.graham_alpha
attribute [well_defined] erdos_283.variants.graham_alpha

/--
Cassels [Ca60] has proved that these conditions on the polynomial imply every sufficiently large
integer is the sum of $p(n_i)$ with distinct $n_i$.
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.cassels :
  ∀ (p : ℚ[X]),
    (∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = z) →
    0 < p.leadingCoeff →
    (¬ ∃ (d : ℤ), d ≥ 2 ∧ ∀ (n : ℤ), n ≥ 1 → ∃ z : ℤ, p.eval (n : ℚ) = d * z) →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
        (∑ n ∈ S, p.eval (n : ℚ)) = (m : ℚ) := by
  sorry

#well_defined_obligations erdos_283.variants.cassels
attribute [well_defined] erdos_283.variants.cassels

/--
Burr has proved this if $p(x)=x^k$ with $k\geq 1$ and if we allow $n_i=n_j$.
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.burr :
  ∀ (k : ℕ), k ≥ 1 →
    ∀ᶠ (m : ℕ) in atTop,
      ∃ M : Multiset ℕ, (∀ n ∈ M, 1 ≤ n) ∧
        (M.map (fun n ↦ 1 / (n : ℚ))).sum = 1 ∧
        (M.map (fun n ↦ (n : ℤ)^k)).sum = (m : ℤ) := by
  sorry

#well_defined_obligations erdos_283.variants.burr
attribute [well_defined] erdos_283.variants.burr

/--
Alekseyev [Al19] has proved this when $p(x)=x^2$, for all $m>8542$.
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.alekseyev :
  ∀ (m : ℕ), m > 8542 →
    ∃ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) ∧
      (∑ n ∈ S, (1 / (n : ℚ))) = 1 ∧
      (∑ n ∈ S, (n : ℤ)^2) = (m : ℤ) := by
  sorry

#well_defined_obligations erdos_283.variants.alekseyev
attribute [well_defined by
  intro x hx
  have := h x hx
  exact_mod_cast (show x ≠ 0 by omega)
  ] erdos_283.variants.alekseyev

/--
van Doorn [vD25] has investigated the question of what 'sufficiently large' means for $p(x)=x$.
van Doorn has also proved the original conjecture for many linear and quadratic polynomials.
For example, if $p(x) = x + b$ with $1 \leq b \leq 5000$, then the conjecture is true.
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.van_doorn_linear :
  ∀ b : ℤ, 1 ≤ b → b ≤ 5000 → Condition (X + C (b : ℚ)) := by
  sorry

#well_defined_obligations erdos_283.variants.van_doorn_linear
attribute [well_defined by
  all_goals try wd_split
  all_goals try first
    | (norm_num; omega) | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | exact Polynomial.X_add_C_ne_zero _
    | (have key : ∀ {k : ℕ} (n : Fin (k + 1) → ℤ), k ≥ 1 → 0 = n 0 → StrictMono n →
           ∀ x ∈ Finset.Icc 1 (Fin.last k), ((n x : ℤ) : ℚ) ≠ 0 := by
         intro k n hk h0 hmono x hx
         have h1 := (Finset.mem_Icc.1 hx).1
         have hx0 : (0 : Fin (k + 1)) < x := by
           rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h1
           rw [Fin.lt_def]
           simp only [Fin.val_zero]
           omega
         have := hmono hx0
         simp only [ne_eq, Int.cast_eq_zero]
         omega
       first
         | exact key _ (by assumption) (by assumption) (by assumption)
         | exact key _ (by assumption) (by assumption) (by assumption) _ (by assumption))
  ] erdos_283.variants.van_doorn_linear

/--
van Doorn [vD25] has proved the original conjecture for many linear and quadratic polynomials.
For example, if $p(x) = x^2 + b$ with $1 \leq b \leq 800$, then the conjecture is true.
-/
@[category research solved, AMS 11]
theorem erdos_283.variants.van_doorn_quadratic :
  ∀ b : ℤ, 1 ≤ b → b ≤ 800 → Condition (X^2 + C (b : ℚ)) := by
  sorry

#well_defined_obligations erdos_283.variants.van_doorn_quadratic
attribute [well_defined by
  all_goals try wd_split
  all_goals try first
    | (norm_num; omega) | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals first
    | exact Polynomial.X_pow_add_C_ne_zero (by norm_num) _
    | (have key : ∀ {k : ℕ} (n : Fin (k + 1) → ℤ), k ≥ 1 → 0 = n 0 → StrictMono n →
           ∀ x ∈ Finset.Icc 1 (Fin.last k), ((n x : ℤ) : ℚ) ≠ 0 := by
         intro k n hk h0 hmono x hx
         have h1 := (Finset.mem_Icc.1 hx).1
         have hx0 : (0 : Fin (k + 1)) < x := by
           rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h1
           rw [Fin.lt_def]
           simp only [Fin.val_zero]
           omega
         have := hmono hx0
         simp only [ne_eq, Int.cast_eq_zero]
         omega
       first
         | exact key _ (by assumption) (by assumption) (by assumption)
         | exact key _ (by assumption) (by assumption) (by assumption) _ (by assumption))
  ] erdos_283.variants.van_doorn_quadratic

end Erdos283
