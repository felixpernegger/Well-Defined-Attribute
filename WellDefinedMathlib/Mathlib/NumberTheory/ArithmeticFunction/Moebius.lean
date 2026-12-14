module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Well-definedness tags for `Mathlib.NumberTheory.ArithmeticFunction.Moebius`

The tags that can first be stated in `Mathlib.NumberTheory.ArithmeticFunction.Moebius` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def ArithmeticFunction.moebius : ArithmeticFunction ℤ
--|   `μ` is the Möbius function. If `n` is squarefree with an even number of distinct prime
--|   factors, `μ n = 1`. If `n` is squarefree with an odd number of distinct prime factors, `μ n =
--|   -1`. If `n` is not squarefree, `μ n = 0`.
-- Arithmetic functions are `0` at `0` (as `cardFactors`); the docstring does not cover `0`.
declare_well_defined (n : ℕ) : ArithmeticFunction.moebius n if n ≠ 0

/-! ## Tags of operations not declared in this module -/
