module

public import WellDefined
public import WellDefined.Mirror
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Tests for well-definedness conditions on Mathlib definitions with junk values. -/

@[expose] public section

/-! ## The Riemann zeta function (pole at `s = 1`, defined point-free in Mathlib) -/

declare_well_defined (s : ℂ) : riemannZeta s if [s ≠ 1]

/--
info: riemannZeta s is well defined if
  s ≠ 1
-/
#guard_msgs in
#well_defined riemannZeta

example : well_defined% riemannZeta 2 := by norm_num
example : ¬ well_defined% riemannZeta 1 := by simp

-- The condition matches Mathlib's own hypotheses.
example (s : ℂ) (h : well_defined% riemannZeta s) :
    DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta h

/-! ## Real functions -/

declare_well_defined (x : ℝ) : Real.log x if [0 < x]
declare_well_defined (x : ℝ) : Real.sqrt x if [0 ≤ x]

/-! Statements of theorems are checked by `@[well_defined]` (their proofs do not matter). -/

@[well_defined]
theorem a : Real.sqrt 1 = 1 := Real.sqrt_one

/--
error: could not prove that 'a'' is well defined assuming its conditions, unsolved obligations:
⊢ 0 ≤ -1
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations a'` shows what is missing)
-/
#guard_msgs in
@[well_defined]
theorem a' : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)

/-! A function passed as an argument has to be well defined everywhere, unless the consumer says
how much of its domain it needs with `DefinedAt`. -/

/--
error: could not prove that 'a''' is well defined assuming its conditions, unsolved obligations:
x : ℝ
⊢ 0 ≤ x
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations a''` shows what is missing)
-/
#guard_msgs in
@[well_defined]
theorem a'' : Set.InjOn Real.sqrt (Set.Ici 0) := fun _ hx _ hy h => (Real.sqrt_inj hx hy).1 h

-- The value applies `f` only on `s`, which is what the condition says.
@[well_defined if ∀ x ∈ s, WellDefined.DefinedAt (f x)]
def InjOn' {α β : Type*} (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃x₁ : α⦄, x₁ ∈ s → ∀ ⦃x₂ : α⦄, x₂ ∈ s → f x₁ = f x₂ → x₁ = x₂

@[well_defined]
theorem a''' : InjOn' Real.sqrt (Set.Ici 0) := fun _ hx _ hy h => (Real.sqrt_inj hx hy).1 h

/--
info: Real.log x is well defined if
  0 < x
-/
#guard_msgs in
#well_defined Real.log

/--
info: √x is well defined if
  0 ≤ x
-/
#guard_msgs in
#well_defined Real.sqrt

example : well_defined% Real.log (Real.exp 1) := Real.exp_pos 1

/-! ## User definitions over `ℂ` -/

@[well_defined if [w ≠ 0]]
noncomputable def cdiv (z w : ℂ) : ℂ := z / w

/--
info: cdiv z w is well defined if
  w ≠ 0
-/
#guard_msgs in
#well_defined cdiv

example (z w : ℂ) (h : well_defined% cdiv z w) : cdiv z w * w = z :=
  div_mul_cancel₀ z h

/-! ## Several conditions over `ℝ` -/

@[well_defined if [0 < x, x ≠ 1, 0 < y]]
noncomputable def logb' (x y : ℝ) : ℝ := Real.log y / Real.log x

/--
info: logb' x y is well defined if
  0 < x
  x ≠ 1
  0 < y
-/
#guard_msgs in
#well_defined logb'

example : well_defined% logb' 2 8 := by norm_num

/-! ## Homes of tags in the mirror of Mathlib (`#well_defined_home`) -/

-- Only declarations of core are used: the home is in the mirror of core.
/--
info: belongs in 'WellDefinedMathlib.Init.Prelude'
(WellDefinedMathlib/Init/Prelude.lean)
-/
#guard_msgs in
#well_defined_home (a b : ℕ) : a - b if b ≤ a

-- Declarations of `Lean`, which is not mirrored, go to `WellDefinedMathlib.Core`.
/--
info: belongs in 'WellDefinedMathlib.Core'
(WellDefinedMathlib/Core.lean)
-/
#guard_msgs in
#well_defined_home (j : Lean.Json) : j.compress if []

-- Batteries is not mirrored either: its tags also mention core (`List`), and go to
-- `WellDefinedMathlib.Core`, not to the first module of Mathlib importing Batteries.
/--
info: belongs in 'WellDefinedMathlib.Core'
(WellDefinedMathlib/Core.lean)
-/
#guard_msgs in
#well_defined_home {α : Type*} [Inhabited α] [Max α] (xs : List α) : xs.max! if xs ≠ []

-- The home is where `DivisionRing` is declared, not where `/` is.
/--
info: belongs in 'WellDefinedMathlib.Mathlib.Algebra.Field.Defs'
(WellDefinedMathlib/Mathlib/Algebra/Field/Defs.lean)
-/
#guard_msgs in
#well_defined_home {α : Type*} [DivisionRing α] (a b : α) : a / b if b ≠ 0

-- The conditions count: `Real.log` is declared in `Mathlib.Analysis.SpecialFunctions.Log.Basic`.
/--
info: belongs in 'WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Basic'
(WellDefinedMathlib/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean)
-/
#guard_msgs in
#well_defined_home (x : ℝ) : Real.sqrt x if 0 ≤ Real.log x
