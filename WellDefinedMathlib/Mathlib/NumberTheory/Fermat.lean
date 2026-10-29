module

public import Mathlib.NumberTheory.Fermat
import all Mathlib.NumberTheory.Fermat
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.NumberTheory.GaussSum
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.Fermat`

Mirror of `Mathlib.NumberTheory.Fermat` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.Fermat`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.fermatNumber (n : ℕ) : ℕ
--|   Fermat numbers: the `n`-th Fermat number is defined as `2^(2^n) + 1`.
-- total

/-! ## Tags of operations not declared in this module -/
