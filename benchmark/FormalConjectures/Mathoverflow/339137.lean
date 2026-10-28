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

-- port: ported from `Archive/benchmark/FormalConjectures/Mathoverflow/339137.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# Mathoverflow 339137

Why do polynomials with coefficients 0,1
 like to have only factors with 0,1
 coefficients?

*Reference:* [mathoverflow/339137](https://mathoverflow.net/questions/339137)
asked by user [*Sil*](https://mathoverflow.net/users/136794/sil)
-/

/-! Mirrored from `FormalConjectures/Mathoverflow/339137.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Mathoverflow/RESULTS.md` for the triage. -/

-- ported: inlined from `FormalConjectures/GreensOpenProblems/28.lean`, which the upstream file imports.

namespace Green28

/-- True if a PMF on $\mathbb{Z}$ is uniformly distributed on its support. -/
@[well_defined]
def IsUniformOnSupport (X : PMF ℤ) : Prop :=
  ∃ (s : Finset ℤ) (hs : s.Nonempty), X = PMF.uniformOfFinset s hs

/--
The discrete convolution of two PMFs on $\mathbb{Z}$, representing the distribution of the sum of
two independent random variables.
-/
@[well_defined]
noncomputable def indepSum (X Y : PMF ℤ) : PMF ℤ := do
  let x ← X
  let y ← Y
  PMF.pure (x + y)

/--
Suppose that $X, Y$ are two finitely-supported independent random variables taking integer values,
and such that $X + Y$ is uniformly distributed on its range. Are $X$ and $Y$ themselves uniformly
distributed on their ranges?
-/
@[category research open, AMS 60]
theorem green_28 : answer(sorry) ↔
  ∀ (X Y : PMF ℤ), -- marginals, independence is built into indepSum
    X.support.Finite ∧ Y.support.Finite ∧ IsUniformOnSupport (indepSum X Y) →
      IsUniformOnSupport X ∧ IsUniformOnSupport Y := by
  sorry

end Green28

open scoped Polynomial
namespace Mathoverflow339137

/--
The predicate that all coefficients of a polynomial are either zero or one.
`P.coeffs` is the finite set of all *nonzero* coefficients of the polynomial `P`.
So `IsZeroOne P` means that every nonzero coefficient of `P` is equal to 1.
Note that zero coefficients are not included in `P.coeffs`.
-/
@[well_defined]
def IsZeroOne (P : ℝ[X]) := P.coeffs ⊆ {1}

-- TODO(lezeau): add statement that coefficients must at least lie in `[0, 1]`

/--
Let $P(x), Q(x) ∈ ℝ[x]$ be two monic polynomials with non-negative coefficients.
If $R(x) = P(x)Q(x)$ is a $0,1$ polynomial (coefficients only from $\{0,1\}$), then $P(x)$ and $Q(x)$
are also $0, 1$ polynomials.
-/
@[category research open, AMS 12]
theorem mathoverflow_339137 (P Q R : ℝ[X]) (hP: P.Monic) (hQ : Q.Monic)
    (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c)
    (h : R = P * Q) (hR : IsZeroOne R) :
    IsZeroOne P ∧ IsZeroOne Q := by
  sorry

#well_defined_obligations mathoverflow_339137
attribute [well_defined] mathoverflow_339137

/--
Green's Open Problem 28 is the probabilistic reformulation of Mathoverflow 339137.

Suppose that $X, Y$ are two finitely-supported independent random variables taking integer values,
and such that $X + Y$ is uniformly distributed on its range. Are $X$ and $Y$ themselves uniformly
distributed on their ranges?

Mathematically, this equivalence is established via Probability Generating Functions (PGFs),
shifting the support to $\mathbb{N}$, and appropriately scaling the coefficients.
-/
@[category textbook, AMS 60]
theorem mathoverflow_339137_probabilistic :
    type_of% Mathoverflow339137.mathoverflow_339137 ↔ type_of% Green28.green_28 := by
  sorry

#well_defined_obligations mathoverflow_339137_probabilistic
attribute [well_defined] mathoverflow_339137_probabilistic

end Mathoverflow339137
