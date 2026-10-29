module

public import FormalConjecturesForMathlib.Algebra.Polynomial.Basic
import all FormalConjecturesForMathlib.Algebra.Polynomial.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Degree.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Polynomial.Eval.Defs
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Algebra.Polynomial.Basic`

Mirror of `FormalConjecturesForMathlib.Algebra.Polynomial.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Algebra.Polynomial.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def BunyakovskyCondition (f : Polynomial ℤ) : Prop
--|   **Bunyakovsky condition** A condition on polynomials in the Schinzel and Bunyakovsky
--|   conjectures. Holds for nonconstant irreducible polynomial with positive leading coefficient.
-- total

--| def SchinzelCondition (fs : Finset (Polynomial ℤ)) : Prop
--|   **Schinzel condition** A condition on sets of polynomials in the Schinzel and Bunyakovsky
--|   conjectures. Holds if for every prime $p$ there exists a natural $n$ such that for every
--|   polynomial $f$ in the set, $p$ does not divide $f(n)$.
-- total

/-! ## Tags of operations not declared in this module -/
