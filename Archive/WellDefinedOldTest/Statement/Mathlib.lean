import WellDefinedOldTest.Mathlib

/-! Tests for `prove_well_defined` on Mathlib statements, notably the Riemann hypothesis.
`riemannZeta`, `Real.log` and `Real.sqrt` are tagged in `WellDefinedTest.Mathlib`. -/

set_option linter.unusedVariables false

open WellDefined Filter Topology

declare_well_defined {α : Type*} [DivisionRing α] (a b : α) : a / b if [b ≠ 0]

/-! ## The Riemann hypothesis -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem rh (x : ℂ) (h : riemannZeta x = 0) : x.re = 1 / 2 ∨ ∃ n : ℕ, x = -2 * n := sorry

-- Not well defined: `h` evaluates `riemannZeta` at a possible pole.
/--
error: could not prove that 'rh' is well defined, unsolved obligations:
x : ℂ
⊢ x ≠ 1
-/
#guard_msgs in
prove_well_defined rh

/--
info: well-definedness obligations of 'rh':
  ✗ ∀ (x : ℂ), x ≠ 1
  ✓ 2 ≠ 0
-/
#guard_msgs in
#well_defined_obligations rh

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem rh' (x : ℂ) (h₁ : x ≠ 1) (h : riemannZeta x = 0) :
    x.re = 1 / 2 ∨ ∃ n : ℕ, x = -2 * n := sorry

prove_well_defined rh'

/--
info: rh'.well_defined : (∀ (x : ℂ), x ≠ 1 → x ≠ 1) ∧ 2 ≠ 0
-/
#guard_msgs in
#check rh'.well_defined

-- `RiemannHypothesis` is a definition of type `Prop`, so its statement is its body, which
-- `#well_defined_obligations` lists. Mathlib's statement puts `s ≠ 1` after `riemannZeta s = 0`,
-- so it is not well defined in the strict (left-to-right) sense ...
/--
info: well-definedness obligations of 'RiemannHypothesis':
  ✗ ∀ (s : ℂ), s ≠ 1
  ✓ 2 ≠ 0
-/
#guard_msgs in
#well_defined_obligations RiemannHypothesis

-- ... and with `for body`, statements using it have to show this.
declare_well_defined : RiemannHypothesis for body

/--
info: RiemannHypothesis is well defined if
  RiemannHypothesis.WellDefinedAt
where RiemannHypothesis.WellDefinedAt unfolds to
  (∀ (s : ℂ), s ≠ 1) ∧ 2 ≠ 0
-/
#guard_msgs in
#well_defined RiemannHypothesis

-- It is equivalent to a well-defined version.
@[well_defined for body]
def RiemannHypothesisWD : Prop :=
  ∀ (s : ℂ) (_ : s ≠ 1) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)), s.re = 1 / 2

/--
info: 'RiemannHypothesisWD' is well defined where its parameters, type and body are: its conditions 'RiemannHypothesisWD.WellDefinedAt', which its uses have to establish:
  ✓ ∀ (s : ℂ), s ≠ 1 → s ≠ 1
  ✓ 2 ≠ 0
-/
#guard_msgs in
#well_defined_obligations RiemannHypothesisWD

-- All obligations of its body hold, which `well_defined_iff` proves (automatically).
well_defined_iff : RiemannHypothesisWD if []

/--
info: RiemannHypothesisWD is always well defined
simplified by 'RiemannHypothesisWD.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined RiemannHypothesisWD

theorem riemannHypothesis_iff : RiemannHypothesis ↔ RiemannHypothesisWD :=
  ⟨fun h s h₁ h₂ h₃ => h s h₂ h₃ h₁, fun h s h₂ h₃ h₁ => h s h₁ h₂ h₃⟩

/-! ## Real analysis side conditions -/

theorem log_le (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

prove_well_defined log_le

theorem log_sq (x : ℝ) : 0 ≤ Real.log (x ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg x])

-- `grind` does not prove this positivity side condition, so it is proven by hand.
/--
error: could not prove that 'log_sq' is well defined, unsolved obligations:
x : ℝ
⊢ 0 < x ^ 2 + 1
-/
#guard_msgs in
prove_well_defined log_sq

prove_well_defined log_sq by positivity

theorem div_sqrt (x y : ℝ) (hy : 0 < y) : x / √y * √y = x :=
  div_mul_cancel₀ x (Real.sqrt_pos.2 hy).ne'

prove_well_defined div_sqrt

/--
info: well-definedness obligations of 'div_sqrt':
  ✓ ∀ (y : ℝ), 0 < y → 0 ≤ y
  ✓ ∀ (y : ℝ), 0 < y → √y ≠ 0
-/
#guard_msgs in
#well_defined_obligations div_sqrt

/-! ## Functions as arguments: `DifferentiableAt` only needs a neighbourhood -/

-- Without further information, `riemannZeta` passed as a function must be defined everywhere.
theorem zeta_diff (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

/--
error: could not prove that 'zeta_diff' is well defined, unsolved obligations:
a : ℂ
⊢ a ≠ 1
-/
#guard_msgs in
prove_well_defined zeta_diff

declare_well_defined {f : ℂ → ℂ} {s : ℂ} : DifferentiableAt ℂ f s if [∀ᶠ y in 𝓝 s, DefinedAt f y]

/--
info: well-definedness obligations of 'zeta_diff':
  ✗ ∀ (s : ℂ), s ≠ 1 → ∀ᶠ (y : ℂ) in 𝓝 s, y ≠ 1
-/
#guard_msgs in
#well_defined_obligations zeta_diff

prove_well_defined zeta_diff by exact eventually_ne_nhds hs

-- Mathlib's own lemma.
prove_well_defined differentiableAt_riemannZeta by exact eventually_ne_nhds hs'
