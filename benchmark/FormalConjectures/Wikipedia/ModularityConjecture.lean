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
import WellDefinedBenchmark

-- port: ported from `Archive/benchmark/FormalConjectures/Wikipedia/ModularityConjecture.lean` by `scripts/benchmark.py port`; see `benchmark/README.md`.

-- tool: context pruning drops hypotheses that the obligations or their proofs need (e.g. a
-- condition implying an obligation through a `∀`, or names used by `intro`).
set_option well_defined.pruneContext false


/-!
# Modularity conjecture

The **Modularity conjecture** (also known as the Shimura-Taniyama-Weil conjecture) states that
every rational elliptic curve is modular, meaning that it can be
associated with a modular form. We state the `a_p` version of the conjecture, which relates the
coefficients of the modular form to the number of points on the elliptic curve over finite fields.

Since we don't have the conductor of the elliptic curve, our definition of `a_p(E)` differs from
that in the literature at primes of bad reduction. For this reason, we state the conjecture with the
assumption that `p ∤ N`, in order to give an equivalent statement.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Modularity_theorem)
- [F. Diamond and J. Shurman, *A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9)

-/

/-! Mirrored from `FormalConjectures/Wikipedia/ModularityConjecture.lean` (formal-conjectures) by
`scripts/benchmark.py`, then maintained by hand (edits marked `-- ported:`). See
`Archive/benchmark/README.md` for the source and the markers, and
`Archive/benchmark/FormalConjectures/Wikipedia/RESULTS.md` for the triage. -/

namespace ModularityConjecture

open Complex CongruenceSubgroup ModularFormClass ModularityConjecture UpperHalfPlane
open scoped Real ModularForm CongruenceSubgroup

/-- The `n`-th Fourier coefficient of a modular form (around the cusp at infinity). -/
@[well_defined]
noncomputable def modularFormAn (n : ℕ) {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : ℂ :=
  (qExpansion N f).coeff n

local notation:73 "a_[" n:0 "]" f:72 => modularFormAn n f

/-- We need to reduce a rational modulo `p`, in practice we won't be dividing by zero since the
conductor of the elliptic curve saves us. -/
@[well_defined if [IsUnit (M := ZMod p) (↑q.den : ZMod p)]
  by all_goals try wd_conds]
def ratRed (q : ℚ) (p : ℕ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- The set of points on an elliptic curve over `ZMod n`. -/
@[well_defined if [∀ (P : ZMod n × ZMod n) (x y : ZMod n), P = (x, y) → well_defined% (ModularityConjecture.ratRed E.a₁ n),
    ∀ (P : ZMod n × ZMod n) (x y : ZMod n), P = (x, y) → well_defined% (ModularityConjecture.ratRed E.a₃ n),
    ∀ (P : ZMod n × ZMod n) (x y : ZMod n), P = (x, y) → well_defined% (ModularityConjecture.ratRed E.a₂ n),
    ∀ (P : ZMod n × ZMod n) (x y : ZMod n), P = (x, y) → well_defined% (ModularityConjecture.ratRed E.a₄ n),
    ∀ (P : ZMod n × ZMod n) (x y : ZMod n), P = (x, y) → well_defined% (ModularityConjecture.ratRed E.a₆ n)]
  by all_goals try wd_conds]
def setOfPointsModN (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :=
  {P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ n * x * y + ratRed E.a₃ n * y =
      x ^ 3 + ratRed E.a₂ n * x ^ 2 + ratRed E.a₄ n * x + ratRed E.a₆ n}

/-- The set of point `mod n` is finite. -/
instance apFintype (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ+) :
    Fintype (setOfPointsModN E p) := by
  rw [setOfPointsModN]
  apply Subtype.fintype _

/-- Note that normally this is written as `p + 1 - #E(𝔽ₚ)`, but since we don't have a point at
infinity on this affine curve we only have `p`. The trace is integer-valued and can be negative. -/
@[well_defined if [well_defined% (ModularityConjecture.setOfPointsModN E p)]
  by all_goals try wd_conds]
noncomputable def WeierstrassCurve.ap (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℤ :=
  (p : ℤ) - Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))

/-- Since we don't have Hecke operators yet, we define this via the q-expansion coefficients. See
 Proposition 5.8.5 of [diamondshurman2005]. -/
@[well_defined if [ModularityConjecture.modularFormAn (1 : ℕ) f = (1 : ℂ) → (∀ (m n : ℕ), m.Coprime n → ModularityConjecture.modularFormAn (n * m) f = ModularityConjecture.modularFormAn n f * ModularityConjecture.modularFormAn m f) → ∀ (p r : ℕ), Nat.Prime p → (2 : ℕ) ≤ r → (↑N : ZMod p) ≠ (0 : ZMod p) → (1 : ℕ) ≤ r,
    ModularityConjecture.modularFormAn (1 : ℕ) f = (1 : ℂ) → (∀ (m n : ℕ), m.Coprime n → ModularityConjecture.modularFormAn (n * m) f = ModularityConjecture.modularFormAn n f * ModularityConjecture.modularFormAn m f) → ∀ (p r : ℕ), Nat.Prime p → (2 : ℕ) ≤ r → (↑N : ZMod p) ≠ (0 : ZMod p) → (↑p : ℂ) = (0 : ℂ) → (0 : ℤ) ≤ k - (1 : ℤ),
    ModularityConjecture.modularFormAn (1 : ℕ) f = (1 : ℂ) → (∀ (m n : ℕ), m.Coprime n → ModularityConjecture.modularFormAn (n * m) f = ModularityConjecture.modularFormAn n f * ModularityConjecture.modularFormAn m f) → ∀ (p r : ℕ), Nat.Prime p → (2 : ℕ) ≤ r → (↑N : ZMod p) ≠ (0 : ZMod p) → (2 : ℕ) ≤ r]
  by all_goals try wd_conds]
def IsNormalisedEigenform {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : Prop :=
  a_[1]f = 1 ∧
  (∀ (m n : ℕ), m.Coprime n → a_[n * m]f = a_[n]f * a_[m]f) ∧
  (∀ (p r : ℕ), p.Prime → 2 ≤ r → (N : ZMod p) ≠ 0 →
    a_[p ^ r]f = a_[p]f * a_[p ^ (r - 1)]f - p ^ (k - 1) * a_[p ^ (r - 2)]f) ∧
  ∀ (p r : ℕ), p.Prime → 2 ≤ r → (N : ZMod p) = 0 → a_[p ^ r]f = (a_[p]f) ^ r

/-- See theorem 8.8.1 of [diamondshurman2005]. -/
@[well_defined if [∀ (N : ℕ+) (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 (↑N : ℕ))) (2 : ℤ)), ModularityConjecture.IsNormalisedEigenform f → ∀ (p : ℕ), Nat.Prime p → (↑(↑N : ℕ) : ZMod p) ≠ (0 : ZMod p) → well_defined% (ModularityConjecture.WeierstrassCurve.ap E p)]
  by all_goals try wd_conds]
def modularityConjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), IsNormalisedEigenform f ∧
    ∀ (p : ℕ), p.Prime → (N : ZMod p) ≠ 0 → a_[p]f = E.ap p

/--
The Modularity Theorem (formerly Shimura-Taniyama-Weil conjecture): every elliptic curve
over $\mathbb{Q}$ is modular.
-/
@[category research solved, AMS 11]
theorem modularity_conjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] : modularityConjecture E := by
  sorry

-- junk, benign: `ratRed` inverts the denominators of the coefficients mod `p` (junk `0` at the
-- finitely many primes dividing one), so `E.ap p` is meaningless there, as it is for an integral but
-- non-minimal model at its extra bad primes. The level `N` is existential and may include those
-- primes (`p`-stabilised newform), so the statement is unaffected.
#well_defined_obligations modularity_conjecture
attribute [well_defined] modularity_conjecture

end ModularityConjecture
