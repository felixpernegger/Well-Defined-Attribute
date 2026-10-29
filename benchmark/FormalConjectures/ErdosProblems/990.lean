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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/ErdosProblems/990.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Erdős Problem 990

*References:*
- [erdosproblems.com/990](https://www.erdosproblems.com/990)
- [APSSV26b] B. Alexeev, M. Putterman, M. Sawhney, M. Sellke, and G. Valiant, *Short proofs in
  combinatorics, probability, and number theory II*. arXiv:2604.06609 (2026).
- [ErTu50] Erdős, P. and Turán, P., *On the distribution of roots of polynomials*. Ann. of Math. (2)
  (1950), 105-119.
- [Ha72b] Hayman, W. K., *Angular value distribution of power series with gaps*. Proc. London Math.
  Soc. (3) (1972), 590-624.
-/

/-! Mirrored from `FormalConjectures/ErdosProblems/990.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/ErdosProblems/RESULTS.md` for the triage. -/

open Polynomial

open scoped Real

namespace Erdos990

open scoped Classical in
-- junk, benign: the root-argument predicate is checked for the roots of `f` (the tag of
-- `Multiset.countP`), and `Complex.arg` is junk at `z = 0` only, which is a root only if
-- `f.coeff 0 = 0` (excluded in `erdos_990` and its variants; old verdict of these statements).
/--
The number of roots of `f`, counted with multiplicity, whose argument lies in `I`. The argument
is normalised to `[0, 2π)`.
-/
@[well_defined if [f ≠ (0 : ℂ[X])]
  by all_goals try wd_conds]
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

/--
For $f = a_0 + \cdots + a_dx^d$, the quantity
$M=\frac{\lvert a_0\rvert+\cdots +\lvert a_d\rvert}{(\lvert a_0\rvert\lvert a_d\rvert)^{1/2}}$.
-/
@[well_defined if [f ≠ (0 : ℂ[X]),
    ∀ (x : ℕ), f ≠ (0 : ℂ[X]),
    ∀ x ∈ Finset.range (f.natDegree + (1 : ℕ)), (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) ((f.coeff : ℕ → ℂ) x : ℂ),
    (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) ((f.coeff : ℕ → ℂ) (0 : ℕ) : ℂ),
    (0 : ℝ) ≤ (Complex.normSq : ℂ → ℝ) f.leadingCoeff,
    (0 : ℝ) ≤ norm (E := ℂ) ((f.coeff : ℕ → ℂ) (0 : ℕ) : ℂ) * ‖f.leadingCoeff‖,
    √(norm (E := ℂ) ((f.coeff : ℕ → ℂ) (0 : ℕ) : ℂ) * ‖f.leadingCoeff‖) ≠ (0 : ℝ)]
  by all_goals try wd_conds]
noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

/--
Let $f=a_0+\cdots+a_dx^d\in \mathbb{C}[x]$ be a polynomial. Is it true that, if $f$ has roots
$z_1,\ldots,z_d$ with corresponding arguments $\theta_1,\ldots,\theta_d\in [0,2\pi]$, then for all
intervals $I\subseteq [0,2\pi]$
$$
\left\lvert (\# \theta_i \in I) - \frac{\lvert I\rvert}{2\pi}d\right\rvert \ll
\left(n\log M\right)^{1/2},
$$
where $n$ is the number of non-zero coefficients of $f$ and
$$
M=\frac{\lvert a_0\rvert+\cdots +\lvert a_d\rvert}{(\lvert a_0\rvert\lvert a_d\rvert)^{1/2}}.
$$

An internal OpenAI model (see [APSSV26b]) has disproved the conjecture, constructing, for every
$n\geq 1$, a polynomial $f$ with $n$ non-zero coefficients such that $M<3$ and with a positive real
zero of multiplicity $n-1$, whence letting $I=[0,c/d]$ for a suitably small $c>0$,
$$
\left\lvert (\# \theta_i \in I) - \frac{\lvert I\rvert}{2\pi}d\right\rvert \geq n-1.
$$
-/
@[category research solved, AMS 12 30, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos990.lean"]
theorem erdos_990 : answer(False) ↔
    ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        C * Real.sqrt ((f.support.card : ℝ) * Real.log (M f)) := by
  sorry

-- junk, benign: the root-argument predicate is checked for the roots of `f`, and `Complex.arg` is
-- junk at `z = 0` only, which is never a root since `f.coeff 0 ≠ 0`. The rest holds: `f ≠ 0`, and
-- `M f ≥ 1` (`|a₀| + |a_d| ≥ 2 √(|a₀| |a_d|)`, or `M f = 1` for constant `f`), so
-- `log (M f) ≥ 0`.
#well_defined_obligations erdos_990
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  all_goals try exact fun h => ‹f.coeff 0 ≠ 0› (by simp [h])
  ] erdos_990

/--
Erdős and Turán [ErTu50] proved such an upper bound with $n$ replaced by $d$.
-/
@[category research solved, AMS 12 30]
theorem erdos_990.variants.erdos_turan :
    ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        C * Real.sqrt ((f.natDegree : ℝ) * Real.log (M f)) := by
  sorry

-- junk, benign: as `erdos_990`, `Complex.arg` is junk only at `z = 0`, never a root of `f` since
-- `f.coeff 0 ≠ 0`; `f ≠ 0` and `M f ≥ 1` hold.
#well_defined_obligations erdos_990.variants.erdos_turan
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  all_goals try exact fun h => ‹f.coeff 0 ≠ 0› (by simp [h])
  ] erdos_990.variants.erdos_turan

/--
Hayman [Ha72b] proved
$$
\left\lvert (\# \theta_i \in I) - \frac{\lvert I\rvert}{2\pi}d\right\rvert \leq n-1,
$$
and noted this is essentially sharp since $f(x)=(x^{p}-1)^{n-1}$ has $n$ non-zero coefficients and
has $1$ as a positive real zero of multiplicity $n-1$ (although for this $f$ the parameter $M$
becomes very large).
-/
@[category research solved, AMS 12 30]
theorem erdos_990.variants.hayman :
    ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        (f.support.card : ℝ) - 1 := by
  sorry

-- junk, benign: as `erdos_990`, `Complex.arg` is junk only at `z = 0`, never a root of `f` since
-- `f.coeff 0 ≠ 0`; `f ≠ 0` holds (proved).
#well_defined_obligations erdos_990.variants.hayman
attribute [well_defined by
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot | wd_leaves
  all_goals try wd_split
  all_goals try first | wd_arith | wd_erdos | wd_lt_tactics | wd_free_bot
  all_goals try exact fun h => ‹f.coeff 0 ≠ 0› (by simp [h])
  ] erdos_990.variants.hayman

/--
An internal OpenAI model (see [APSSV26b]) has disproved the conjecture, constructing, for every
$n\geq 1$, a polynomial $f$ with $n$ non-zero coefficients such that $M<3$ and with a positive real
zero of multiplicity $n-1$.
-/
@[category research solved, AMS 12 30]
theorem erdos_990.variants.counterexample :
    ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 := by
  sorry

#well_defined_obligations erdos_990.variants.counterexample
attribute [well_defined by
  -- sorry: `f.coeff 0 ≠ 0` gives `f ≠ 0`, so `M f` is defined (`√(‖f 0‖ * ‖lead f‖) ≠ 0`).
  all_goals sorry
  ] erdos_990.variants.counterexample

end Erdos990
