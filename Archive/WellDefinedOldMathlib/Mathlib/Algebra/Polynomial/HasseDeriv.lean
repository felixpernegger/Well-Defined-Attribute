import Mathlib.Algebra.Polynomial.HasseDeriv
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Polynomial.Derivative
import WellDefinedOldMathlib.Mathlib.Data.ENat.Basic
import WellDefinedOldMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedOldMathlib.Mathlib.Data.Finset.Density

/-!
# Well-definedness tags for `Mathlib.Algebra.Polynomial.HasseDeriv`

Mirror of `Mathlib.Algebra.Polynomial.HasseDeriv` (see `Archive/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.Polynomial.HasseDeriv`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Polynomial.hasseDeriv.{u_1} {R : Type u_1} [Semiring R] (k : ℕ) :
--|    Polynomial R →ₗ[R] Polynomial R
--|   The `k`th Hasse derivative of a polynomial `∑ a_i X^i` is `∑ (i.choose k) a_i X^(i-k)`. It
--|   satisfies `k! * (hasse_deriv k f) = derivative^[k] f`.
-- total

/-! ## Tags of operations not declared in this module -/
