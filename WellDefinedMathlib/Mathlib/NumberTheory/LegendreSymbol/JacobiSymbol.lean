module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import all Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.GaussSum
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol`

Mirror of `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def jacobiSym (a : ℤ) (b : ℕ) : ℤ
--|   The Jacobi symbol of `a` and `b`
-- Questionable: the module docstring says it "gives less meaningful values" for even `b` (e.g.
-- `J(a | 0) = 1`, `zero_right`): the Jacobi symbol is defined for odd `b` only.
declare_well_defined (a : ℤ) (b : ℕ) : jacobiSym a b if Odd b

--| def qrSign (m n : ℕ) : ℤ
--|   The bi-multiplicative map giving the sign in the Law of Quadratic Reciprocity
-- Questionable: "the sign in the Law of Quadratic Reciprocity", which exists for odd `m`, `n`
-- only (`neg_one_pow`, `symm`); for even arguments it is `J(χ₄ m | n)`, possibly `0`.
declare_well_defined (m n : ℕ) : qrSign m n if [Odd m, Odd n]

/-! ## Tags of operations not declared in this module -/
