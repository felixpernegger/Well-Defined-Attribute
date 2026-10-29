module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import all Mathlib.NumberTheory.LSeries.DirichletContinuation
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.GaussSum
public import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.RiemannZeta
public import WellDefinedMathlib.Mathlib.NumberTheory.PrimeCounting

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LSeries.DirichletContinuation`

Mirror of `Mathlib.NumberTheory.LSeries.DirichletContinuation` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.LSeries.DirichletContinuation`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def DirichletCharacter.LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
--|    ℂ
--|   The unique meromorphic function `ℂ → ℂ` which agrees with `∑' n : ℕ, χ n / n ^ s` wherever the
--|   latter is convergent. This is constructed as a linear combination of Hurwitz zeta functions.
--|
--|   Note that this is not the same as `LSeries χ`: they agree in the convergence range, but
--|   `LSeries χ s` is defined to be `0` if `re s ≤ 1`.
-- Pole at `s = 1` for the trivial character (`differentiableAt_LFunction`), as `riemannZeta`.
declare_well_defined {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
  DirichletCharacter.LFunction χ s if s ≠ 1 ∨ χ ≠ 1

--| abbrev DirichletCharacter.LFunctionTrivChar (N : ℕ) [NeZero N] (s : ℂ) : ℂ
--|   The `L`-function of the trivial character mod `N`.
-- `LFunctionTrivChar` is an `abbrev`; the pattern keeps it as the head.
declare_well_defined (N : ℕ) [NeZero N] (s : ℂ) :
  DirichletCharacter.LFunctionTrivChar N s if s ≠ 1

--| def DirichletCharacter.gammaFactor {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ
--|   The Archimedean Gamma factor: `Gammaℝ s` if `χ` is even, and `Gammaℝ (s + 1)` otherwise.
-- `Gammaℝ` has poles at `0, -2, -4, …` (where `Gamma` takes the junk value `0`).
declare_well_defined {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
  DirichletCharacter.gammaFactor χ s if
    [χ.Even → ∀ n : ℕ, s ≠ -(2 * n), ¬χ.Even → ∀ n : ℕ, s ≠ -(2 * n + 1)]

--| def DirichletCharacter.completedLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
--|    (s : ℂ) : ℂ
--|   The completed L-function of a Dirichlet character, almost everywhere equal to `LFunction χ s *
--|   gammaFactor χ s`.
-- Poles at `s = 1` (trivial character) and `s = 0` (modulus `1`), as
-- `differentiableAt_completedLFunction` and `completedRiemannZeta`.
declare_well_defined {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
  DirichletCharacter.completedLFunction χ s if [s ≠ 0 ∨ N ≠ 1, s ≠ 1 ∨ χ ≠ 1]

--| def DirichletCharacter.rootNumber {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ
--|   Global root number of `χ` (for `χ` primitive; junk otherwise). Defined as `gaussSum χ
--|   stdAddChar / I ^ a / N ^ (1 / 2)`, where `a = 0` if even, `a = 1` if odd. (The factor `1 / I ^
--|   a` is the Archimedean root number.) This is a complex number of absolute value 1.
declare_well_defined {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.rootNumber χ if χ.IsPrimitive by
  · exact pow_ne_zero _ Complex.I_ne_zero
  · intro h
    exact absurd (Nat.cast_eq_zero.1 h) (NeZero.ne N)
  · simp [Complex.cpow_eq_zero_iff, NeZero.ne]

--| abbrev DirichletCharacter.LFunctionTrivChar₁ (n : ℕ) [NeZero n] : ℂ → ℂ
--|   The function obtained by "multiplying away" the pole of `L χ` for a trivial Dirichlet
--|   character `χ`. Its (negative) logarithmic derivative is used to prove Dirichlet's Theorem on
--|   primes in arithmetic progression.
-- The pole is multiplied away and the value at `1` is the residue.
-- total

/-! ## Tags of operations not declared in this module -/
