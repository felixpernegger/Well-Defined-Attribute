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

-- port: ported from `Archive/benchmark/FormalConjectures/Arxiv/1102.4662/AtiyahSutcliffe.lean` by `Archive/scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops instance binders (`[Fintype V]`, …) that obligations need.
set_option well_defined.pruneContext false


/-!
# The first Atiyah--Sutcliffe conjecture

Atiyah and Sutcliffe associate a homogeneous binary polynomial to each point
in a configuration of distinct points in Euclidean three-space. Their first
conjecture says that these polynomials are always linearly independent.

*References:*
- M. F. Atiyah and P. M. Sutcliffe,
  [The Geometry of Point Particles](https://doi.org/10.1098/rspa.2001.0913)
- Marcin Mazur and Bogdan V. Petrenko,
  [On the conjectures of Atiyah and Sutcliffe](https://arxiv.org/abs/1102.4662)
-/

/-! Mirrored from `FormalConjectures/Arxiv/1102.4662/AtiyahSutcliffe.lean` (formal-conjectures) by
`Archive/scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Arxiv/RESULTS.md` for the triage. -/

namespace AtiyahSutcliffe

noncomputable section

open MvPolynomial

/-- A point of Euclidean three-space. -/
@[well_defined]
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- A deterministic projective lift of a direction in $\mathbb{R}^3$ to a pair of complex
numbers.

Away from the north pole this is the representative $(z / w, 1)$ from stereographic
projection. At the north pole the denominator vanishes, so we use $(1, 0)$.

This is an unnormalized lift that does not impose the antisymmetric $\mathrm{SU}(2)$ convention
of Atiyah–Sutcliffe. Since linear independence is invariant under rescaling each polynomial by
a nonzero constant, this suffices for Conjecture 1. It would not suffice for Conjectures 2 or 3,
which depend on the normalization $|z|^2 + |w|^2 = 1$. -/
-- The division is guarded by the `if` (the cast to `ℂ` of a nonzero real is nonzero).
@[well_defined by exact_mod_cast ‹¬_›]
def directionLift (v : Point) : ℂ × ℂ :=
  if ‖v‖ - v 2 = 0 then
    (1, 0)
  else
    (((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (‖v‖ - v 2 : ℝ), 1)

/-- The homogeneous linear factor determined by a lifted direction. -/
@[well_defined]
def linearFactor (zw : ℂ × ℂ) : MvPolynomial (Fin 2) ℂ :=
  C zw.1 * X 0 - C zw.2 * X 1

/-- The polynomial associated to point `i` in a finite configuration `x`. -/
@[well_defined if [∀ x_1 ∈ Finset.erase Finset.univ i, well_defined% (AtiyahSutcliffe.linearFactor (AtiyahSutcliffe.directionLift (x x_1 - x i)))]
  by all_goals try wd_conds]
def pointPolynomial {n : ℕ} (x : Fin n → Point) (i : Fin n) :
    MvPolynomial (Fin 2) ℂ :=
  ∏ j ∈ Finset.univ.erase i, linearFactor (directionLift (x j - x i))

@[category test, AMS 51 70]
theorem directionLift_northPole :
    directionLift (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = (1, 0) := by
  simp [directionLift]

@[category test, AMS 51 70]
theorem directionLift_xAxis :
    directionLift (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = (1, 1) := by
  simp [directionLift]

-- ported: `MvPolynomial.coeff` is no longer a constant in Mathlib v4.35 (`p.coeff m` still works).
@[category test, AMS 51 70]
theorem linearFactor_directionLift_ne_zero (v : Point) :
    linearFactor (directionLift v) ≠ 0 := by
  rw [directionLift]
  split
  · intro h
    have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (Finsupp.single 0 1)) h
    simp [linearFactor, coeff_X] at this
  · intro h
    have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (Finsupp.single 1 1)) h
    simp [linearFactor, coeff_X, Finsupp.single_eq_single_iff] at this

@[category test, AMS 51 70]
theorem onePoint_polynomial (x : Fin 1 → Point) : pointPolynomial x 0 = 1 := by
  simp [pointPolynomial]

@[category test, AMS 51 70]
theorem onePoint_linearIndependent (x : Fin 1 → Point) :
    LinearIndependent ℂ (pointPolynomial x) := by
  rw [linearIndependent_unique_iff]
  simp [pointPolynomial]

@[category test, AMS 51 70]
theorem twoPoint_xAxis_polynomial :
    let x : Fin 2 → Point := fun i =>
      if i = 0 then 0 else EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    pointPolynomial x 0 = X 0 - X 1 := by
  dsimp
  rw [pointPolynomial, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  simp [linearFactor, directionLift]

/-- [Atiyah–Sutcliffe Conjecture 1](https://doi.org/10.1098/rspa.2001.0913), stated as
Conjecture 1.1 in [Mazur–Petrenko](https://arxiv.org/abs/1102.4662): the configuration
polynomials are linearly independent. -/
@[category research open, AMS 51 70]
theorem conjecture_one {n : ℕ} (x : Fin n → Point) (hx : Function.Injective x) :
    LinearIndependent ℂ (pointPolynomial x) := by
  sorry

#well_defined_obligations conjecture_one
attribute [well_defined] conjecture_one

end

end AtiyahSutcliffe
