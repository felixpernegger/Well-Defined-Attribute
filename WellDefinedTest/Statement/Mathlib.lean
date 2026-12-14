module

public import WellDefinedTest.Mathlib

/-! Tests for the checks of `@[well_defined]` on Mathlib statements, notably the Riemann hypothesis.
`riemannZeta`, `Real.log` and `Real.sqrt` are tagged in `WellDefinedTest.Mathlib`. -/

@[expose] public section

set_option linter.unusedVariables false
-- Untagged definitions are tested on purpose (the linter has its own tests in `Linter.lean`).
set_option linter.wellDefined.untagged false

open WellDefined Filter Topology

set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Type*} [DivisionRing α] (a b : α) : a / b if [b ≠ 0]

/-! ## The Riemann hypothesis -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem rh (x : ℂ) (h : riemannZeta x = 0) : x.re = 1 / 2 ∨ ∃ n : ℕ, x = -2 * n := sorry

-- Not well defined: `h` evaluates `riemannZeta` at a possible pole.
/--
error: could not prove that 'rh' is well defined assuming its conditions, unsolved obligations:
x : ℂ
⊢ x ≠ 1
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations rh` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] rh

/--
info: rh x h is well defined if
  x ≠ 1
  riemannZeta x = 0 → 2 ≠ 0
-/
#guard_msgs in
#well_defined_obligations rh

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem rh' (x : ℂ) (h₁ : x ≠ 1) (h : riemannZeta x = 0) :
    x.re = 1 / 2 ∨ ∃ n : ℕ, x = -2 * n := sorry

attribute [well_defined] rh'

/--
info: rh'.well_defined : (∀ (x : ℂ), x ≠ 1 → x ≠ 1) ∧ ∀ (x : ℂ), x ≠ 1 → riemannZeta x = 0 → 2 ≠ 0
-/
#guard_msgs in
#check rh'.well_defined

-- `RiemannHypothesis` is an untagged definition, so it is always well defined; parts of it are
-- tagged (`riemannZeta`). Mathlib's statement puts `s ≠ 1` after `riemannZeta s = 0`, so it is not
-- well defined in the strict (left-to-right) sense ...
/--
info: RiemannHypothesis is always well defined, as it is untagged.

Warning: The definition of RiemannHypothesis uses terms that have conditions:
  riemannZeta s
  1 / 2
-/
#guard_msgs in
#well_defined_obligations RiemannHypothesis

-- ... which cannot be fixed by tagging it, as it is declared in another module.
/--
error: `well_defined` can only be applied to declarations of the current module; use `declare_well_defined (x : α) … : RiemannHypothesis x … if [...]` instead
-/
#guard_msgs in
attribute [well_defined] RiemannHypothesis

-- It is equivalent to a well-defined version.
@[well_defined]
def RiemannHypothesisWD : Prop :=
  ∀ (s : ℂ) (_ : s ≠ 1) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)), s.re = 1 / 2

-- The tag defines it as always well defined, and its check proves the obligations of its value
-- (the certificate `RiemannHypothesisWD.well_defined`).
/--
info: RiemannHypothesisWD is always well defined
-/
#guard_msgs in
#well_defined_obligations RiemannHypothesisWD

theorem riemannHypothesis_iff : RiemannHypothesis ↔ RiemannHypothesisWD :=
  ⟨fun h s h₁ h₂ h₃ => h s h₂ h₃ h₁, fun h s h₂ h₃ h₁ => h s h₁ h₂ h₃⟩

/-! ## Real analysis side conditions -/

theorem log_le (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

attribute [well_defined] log_le

theorem log_sq (x : ℝ) : 0 ≤ Real.log (x ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg x])

-- `grind` does not prove this positivity side condition, so it is proven by hand.
/--
error: could not prove that 'log_sq' is well defined assuming its conditions, unsolved obligations:
x : ℝ
⊢ 0 < x ^ 2 + 1
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations log_sq` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] log_sq

attribute [well_defined by positivity] log_sq

theorem div_sqrt (x y : ℝ) (hy : 0 < y) : x / √y * √y = x :=
  div_mul_cancel₀ x (Real.sqrt_pos.2 hy).ne'

attribute [well_defined] div_sqrt

/--
info: div_sqrt x y hy is well defined if
  0 < y → 0 ≤ y
  0 < y → √y ≠ 0
-/
#guard_msgs in
#well_defined_obligations div_sqrt

/-! ## Functions as arguments: `DifferentiableAt` only needs a neighbourhood -/

-- Without further information, `riemannZeta` passed as a function must be defined everywhere.
theorem zeta_diff (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

/--
error: could not prove that 'zeta_diff' is well defined assuming its conditions, unsolved obligations:
s : ℂ
hs : s ≠ 1
a : ℂ
⊢ a ≠ 1
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations zeta_diff` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] zeta_diff

-- (Trusted: the body of `DifferentiableAt` does not show that `f` is only needed near `s`.)
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {f : ℂ → ℂ} {s : ℂ} :
    DifferentiableAt ℂ f s if [∀ᶠ y in 𝓝 s, DefinedAt (f y)]

/--
info: zeta_diff s hs is well defined if
  s ≠ 1 → ∀ᶠ (y : ℂ) in 𝓝 s, y ≠ 1
-/
#guard_msgs in
#well_defined_obligations zeta_diff

attribute [well_defined by exact eventually_ne_nhds hs] zeta_diff

-- Mathlib's own lemmas cannot be tagged (only declarations of the current module), but their
-- obligations can be listed.
/--
info: differentiableAt_riemannZeta {s} hs' is well defined if
  s ≠ 1 → ∀ᶠ (y : ℂ) in 𝓝 s, y ≠ 1
-/
#guard_msgs in
#well_defined_obligations differentiableAt_riemannZeta
