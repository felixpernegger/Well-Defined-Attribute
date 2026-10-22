import Mathlib.NumberTheory.LSeries.DirichletContinuation
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Combinatorics.Matroid.Circuit
import WellDefinedMathlib.Mathlib.NumberTheory.ArithmeticFunction.Misc
import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.RiemannZeta
import WellDefinedMathlib.Mathlib.NumberTheory.PrimeCounting

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LSeries.DirichletContinuation`

Mirror of `Mathlib.NumberTheory.LSeries.DirichletContinuation` (see `old/scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.LSeries.DirichletContinuation`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def DirichletCharacter.LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
--|    ℂ
--|   The unique meromorphic function `ℂ → ℂ` which agrees with `∑' n : ℕ, χ n / n ^ s` wherever the
--|   latter is convergent. This is constructed as a linear combination of Hurwitz zeta functions.
--|
--|   Note that this is not the same as `LSeries χ`: they agree in the convergence range, but
--|   `LSeries χ s` is defined to be `0` if `re s ≤ 1`.

--| abbrev DirichletCharacter.LFunctionTrivChar (N : ℕ) [NeZero N] (s : ℂ) : ℂ
--|   The `L`-function of the trivial character mod `N`.

--| def DirichletCharacter.gammaFactor {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ
--|   The Archimedean Gamma factor: `Gammaℝ s` if `χ` is even, and `Gammaℝ (s + 1)` otherwise.

--| def DirichletCharacter.completedLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
--|    (s : ℂ) : ℂ
--|   The completed L-function of a Dirichlet character, almost everywhere equal to `LFunction χ s *
--|   gammaFactor χ s`.

--| def DirichletCharacter.rootNumber {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ
--|   Global root number of `χ` (for `χ` primitive; junk otherwise). Defined as `gaussSum χ
--|   stdAddChar / I ^ a / N ^ (1 / 2)`, where `a = 0` if even, `a = 1` if odd. (The factor `1 / I ^
--|   a` is the Archimedean root number.) This is a complex number of absolute value 1.
declare_well_defined {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.rootNumber χ if χ.IsPrimitive

--| abbrev DirichletCharacter.LFunctionTrivChar₁ (n : ℕ) [NeZero n] : ℂ → ℂ
--|   The function obtained by "multiplying away" the pole of `L χ` for a trivial Dirichlet
--|   character `χ`. Its (negative) logarithmic derivative is used to prove Dirichlet's Theorem on
--|   primes in arithmetic progression.

/-! ## Tags of operations not declared in this module -/
