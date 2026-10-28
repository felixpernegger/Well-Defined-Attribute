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

-- port: ported from `Archive/benchmark/FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Integer values of $\tan(\arctan 1 + \arctan 2 + \cdots + \arctan n)$

*References:*
- [arxiv/2607.05739](https://arxiv.org/abs/2607.05739)
  **Integer values of $\tan(\arctan 1+\arctan 2+\cdots+\arctan n)$ are rare** by *Ken Ono*
- [AMM08] T. Amdeberhan, L. A. Medina, and V. H. Moll, *Arithmetical properties of a sequence
  arising from an arctangent sum*, J. Number Theory 128 (2008), no. 6, 1807-1846.
- [TanArctan](https://github.com/AxiomMath/TanArctan), a Lean formalisation of the three
  results of [Ono26], MIT licensed. Its `P`, `A`, `B` and `x` are the definitions used
  here.
-/

/-! Mirrored from `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Arxiv/RESULTS.md` for the triage. -/

open Finset

namespace Arxiv.«2607.05739»

/-- $Z_n = \prod_{k=1}^n (1 + ik)$, in the Gaussian integers. -/
@[well_defined]
def gaussProd (n : ℕ) : GaussianInt := ∏ k ∈ Finset.Icc 1 n, (⟨1, (k : ℤ)⟩ : GaussianInt)

/-- $A_n = \operatorname{Re} Z_n$. -/
@[well_defined if [well_defined% (Arxiv.«2607.05739».gaussProd n)]
  by all_goals try wd_conds]
def A (n : ℕ) : ℤ := (gaussProd n).re

/-- $B_n = \operatorname{Im} Z_n$. -/
@[well_defined if [well_defined% (Arxiv.«2607.05739».gaussProd n)]
  by all_goals try wd_conds]
def B (n : ℕ) : ℤ := (gaussProd n).im

/-- $x_n = \tan\left(\sum_{k=1}^n \arctan k\right) = B_n / A_n$. -/
-- The condition is `A n ≠ 0`, which holds for all `n` (`A_ne_zero`).
@[well_defined if [Arxiv.«2607.05739».A n ≠ (0 : ℤ)]
  by all_goals try first | wd_conds | exact_mod_cast h_wd]
noncomputable def x (n : ℕ) : ℚ := (B n : ℚ) / (A n : ℚ)

/-- $A_n \neq 0$: otherwise $Z_n = i B_n$ and $\prod_{k=1}^n (1 + k^2) = |Z_n|^2 = B_n^2$ would be
a square, which by Cilleruelo (*Squares in $(1^2+1)\cdots(n^2+1)$*, J. Number Theory 2008) only
happens for $n = 3$, where $Z_3 = -10$. -/
@[category API, AMS 11]
lemma A_ne_zero (n : ℕ) : A n ≠ 0 := by
  -- sorry: Cilleruelo's theorem, see the docstring.
  sorry

/-- $x_n$ takes an integer value.

Stated as $A_n \mid B_n$ rather than as `∃ m : ℤ, x n = m`, so that it still says the right
thing if $A_n$ were ever $0$. There $x_n$ is a pole of the tangent rather than an integer, but
`(B n : ℚ) / 0` is `0` in Lean and would count as one. The two agree whenever $A_n \neq 0$,
which holds for every $n \leq 3000$. -/
@[well_defined if [well_defined% (Arxiv.«2607.05739».A n),
    well_defined% (Arxiv.«2607.05739».B n)]
  by all_goals try wd_conds]
def IsIntegerValue (n : ℕ) : Prop := A n ∣ B n

instance (n : ℕ) : Decidable (IsIntegerValue n) := by unfold IsIntegerValue; infer_instance

/--
**Conjecture (Amdeberhan-Medina-Moll, 2008).** For every integer $n \geq 5$, the value
$$x_n = \tan(\arctan 1 + \arctan 2 + \cdots + \arctan n)$$
is not an integer.
-/
@[category research open, AMS 11]
theorem tan_arctan_sum_not_integer :
    answer(sorry) ↔ ∀ n : ℕ, 5 ≤ n → ¬ IsIntegerValue n := by
  sorry

#well_defined_obligations tan_arctan_sum_not_integer
attribute [well_defined] tan_arctan_sum_not_integer

/-- $x_n$ satisfies $x_1 = 1$ and $x_n = \dfrac{x_{n-1} + n}{1 - n x_{n-1}}$, which is the
tangent addition formula. -/
@[category textbook, AMS 11]
theorem x_succ (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) := by
  sorry

-- The obligations are `A m ≠ 0` (no pole of the tangent): with junk, `x_succ` would be equivalent
-- to it (at `A n = 0` the left side is `-1 / (n + 1)`, the right side `n + 1`), so it matters.
#well_defined_obligations x_succ
attribute [well_defined by
  all_goals first
    | exact A_ne_zero _
    -- sorry: `A (n + 1) = A n - (n + 1) B n = A n (1 - (n + 1) x n)` (from `Z (n + 1) = Z n (1 +
    -- (n + 1) i)`), and `A (n + 1) ≠ 0`.
    | sorry
  ] x_succ

/-- $x_n$ is the tangent of the partial sum of arctangents it is named for. -/
@[category textbook, AMS 11]
theorem x_eq_tan_sum_arctan (n : ℕ) (hn : 1 ≤ n) :
    (x n : ℝ) = Real.tan (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  sorry

#well_defined_obligations x_eq_tan_sum_arctan
attribute [well_defined by
  all_goals first
    | exact A_ne_zero _
    -- sorry: `Z n = |Z n| e^{iθ}` with `θ = ∑ k ∈ Icc 1 n, arctan k`, so `A n = |Z n| cos θ` and
    -- `cos θ ≠ 0` by `A_ne_zero`.
    | sorry
  ] x_eq_tan_sum_arctan

/-- $\omega_n = A_n^2 + B_n^2 = \prod_{k=1}^n (1 + k^2)$, the norm of $Z_n$. -/
@[well_defined if [well_defined% (Arxiv.«2607.05739».A n),
    well_defined% (Arxiv.«2607.05739».B n)]
  by all_goals try wd_conds]
def omega (n : ℕ) : ℕ := (A n).natAbs ^ 2 + (B n).natAbs ^ 2

-- port: `omega_ne_zero` is moved before `kernel`, whose check uses it.
/-- `Z n ≠ 0`, as a product of nonzero Gaussian integers, so `ω n ≠ 0`. -/
@[category API, AMS 11]
lemma omega_ne_zero (n : ℕ) : omega n ≠ 0 := by
  have hZ : gaussProd n ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ h => by
    have := congrArg Zsqrtd.re h
    simp at this
  intro h
  apply hZ
  simp only [omega, A, B, Nat.add_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, Int.natAbs_eq_zero] at h
  exact Zsqrtd.ext h.1 h.2

/-- The squarefree kernel $K_n$ of $\omega_n$: the product of the primes dividing it to an
odd power, so `1` when there are none. -/
-- `ω n ≠ 0` (`omega_ne_zero`).
@[well_defined by all_goals (intros; exact omega_ne_zero _)]
def kernel (n : ℕ) : ℕ :=
  ∏ p ∈ (omega n).primeFactors.filter (fun p => Odd ((omega n).factorization p)), p

/-- $a_n = \sum_{k=1}^n \arctan(1/k)$. -/
-- `k ∈ Icc 1 n` is nonzero.
@[well_defined by
  intro k hk
  simp only [Finset.mem_Icc] at hk
  exact_mod_cast (by omega : k ≠ 0)]
noncomputable def angleSum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.arctan (1 / (k : ℝ))

/-- The exceptional set $E = \{n \geq 5 : |x_n| > n/2 + 1\}$. An index with $A_n = 0$ is a
pole of the tangent rather than a large value, and is counted in, reading $|x_n|$ as infinite. -/
@[well_defined]
def exceptional : Set ℕ := {n | 5 ≤ n ∧ (A n = 0 ∨ ((n : ℚ) / 2 + 1 < |x n|))}

/--
An integer value is divisible in a way that forces it to be large: if $x_n = m$ then
$K_n \mid 1 + m^2$, and $|m| \geq \sqrt{K_n - 1}$ once $K_n > 1$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AxiomMath/TanArctan/blob/5382d3c20ee3f30e2cbd84362eb07a7e93250348/output/solution.lean#L176"]
theorem kernel_dvd_of_eq_intCast {n : ℕ} (hn : 1 ≤ n) (hA : A n ≠ 0) {m : ℤ}
    (hx : x n = (m : ℚ)) :
    ((kernel n : ℤ) ∣ (1 + m ^ 2)) ∧
      (1 < kernel n → Real.sqrt ((kernel n : ℝ) - 1) ≤ |(m : ℝ)|) := by
  sorry

#well_defined_obligations kernel_dvd_of_eq_intCast
attribute [well_defined by
  all_goals rename_i h
  all_goals exact sub_nonneg.2 (by exact_mod_cast h.le)
  ] kernel_dvd_of_eq_intCast

/-- Every exceptional index sits close to a multiple of $\pi/2$ in angle. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AxiomMath/TanArctan/blob/5382d3c20ee3f30e2cbd84362eb07a7e93250348/output/solution.lean#L453"]
theorem exists_near_half_pi {n : ℕ} (hn : n ∈ exceptional) :
    ∃ j : ℤ, |angleSum n - (j : ℝ) * (Real.pi / 2)| < 2 / (n : ℝ) := by
  sorry

#well_defined_obligations exists_near_half_pi
attribute [well_defined by
  all_goals exact_mod_cast (by have := hn.1; omega : n ≠ 0)
  ] exists_near_half_pi

/-- The exceptional indices are sparse: $\#(E \cap [1,N]) = O(\log N)$. This is the sense in
which integer values are rare, and it is what [Ono26] proves. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/AxiomMath/TanArctan/blob/5382d3c20ee3f30e2cbd84362eb07a7e93250348/output/solution.lean#L975"]
theorem exceptional_ncard_le : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
    ((exceptional ∩ Set.Icc 1 N).ncard : ℝ) ≤ C * Real.log N := by
  sorry

-- junk, benign: `log N` at `N = 0` (`0 < N` fails for `N₀ = 0`); there `exceptional ∩ Icc 1 0 = ∅`,
-- and `N₀` can be taken positive anyway.
#well_defined_obligations exceptional_ncard_le
attribute [well_defined by
  all_goals try exact (Set.finite_Icc 1 _).inter_of_right _
  ] exceptional_ncard_le

/-- The four integer values the conjecture leaves out. -/
@[category test, AMS 11]
theorem isIntegerValue_of_le_four :
    IsIntegerValue 1 ∧ IsIntegerValue 2 ∧ IsIntegerValue 3 ∧ IsIntegerValue 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- $x_1 = 1$, $x_2 = -3$, $x_3 = 0$, $x_4 = 4$. -/
@[category test, AMS 11]
theorem x_values : x 1 = 1 ∧ x 2 = -3 ∧ x 3 = 0 ∧ x 4 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [x, A, B]; norm_num [gaussProd, Finset.prod_Icc_succ_top]

/-- The conjecture holds at the first few values it covers. -/
@[category test, AMS 11]
theorem not_isIntegerValue_of_mem_Icc_five_ten :
    ∀ n ∈ Finset.Icc 5 10, ¬ IsIntegerValue n := by
  decide

end Arxiv.«2607.05739»
