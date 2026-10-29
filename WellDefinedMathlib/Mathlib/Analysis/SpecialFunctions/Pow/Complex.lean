module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import all Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Well-definedness tags for `Mathlib.Analysis.SpecialFunctions.Pow.Complex`

Mirror of `Mathlib.Analysis.SpecialFunctions.Pow.Complex` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.Analysis.SpecialFunctions.Pow.Complex`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Complex.cpow (x y : ℂ) : ℂ
--|   The complex power function `x ^ y`, given by `x ^ y = exp(y log x)` (where `log` is the
--|   principal determination of the logarithm), unless `x = 0` where one sets `0 ^ 0 = 1` and `0 ^
--|   y = 0` for `y ≠ 0`.
-- Questionable: `0 ^ y = 0` for `y ≠ 0` is documented, but for `re y ≤ 0` the
-- power `0 ^ y` has no value (it is unbounded or oscillates near `0`).
declare_well_defined (x y : ℂ) : Complex.cpow x y if x = 0 → y = 0 ∨ 0 < y.re

--| instance Complex.instPow : Pow ℂ ℂ

/-! ## Tags of operations not declared in this module -/
