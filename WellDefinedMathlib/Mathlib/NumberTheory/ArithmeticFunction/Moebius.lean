module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import all Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Well-definedness tags for `Mathlib.NumberTheory.ArithmeticFunction.Moebius`

Mirror of `Mathlib.NumberTheory.ArithmeticFunction.Moebius` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.ArithmeticFunction.Moebius`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def ArithmeticFunction.moebius : ArithmeticFunction ℤ
--|   `μ` is the Möbius function. If `n` is squarefree with an even number of distinct prime
--|   factors, `μ n = 1`. If `n` is squarefree with an odd number of distinct prime factors, `μ n =
--|   -1`. If `n` is not squarefree, `μ n = 0`.
-- Arithmetic functions are `0` at `0` (as `cardFactors`); the docstring does not cover `0`.
declare_well_defined (n : ℕ) : ArithmeticFunction.moebius n if n ≠ 0

--| instance ArithmeticFunction.instInvertibleNatToArithmeticFunctionZeta.{u_1} {R : Type u_1}
--|    [CommRing R] : Invertible ↑ArithmeticFunction.zeta

--| def ArithmeticFunction.zetaUnit.{u_1} {R : Type u_1} [CommRing R] :
--|    (ArithmeticFunction R)ˣ
--|   A unit in `ArithmeticFunction R` that evaluates to `ζ`, with inverse `μ`.
-- total

/-! ## Tags of operations not declared in this module -/
