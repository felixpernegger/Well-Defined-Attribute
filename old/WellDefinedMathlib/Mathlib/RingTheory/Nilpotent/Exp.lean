import Mathlib.RingTheory.Nilpotent.Exp
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Algebra.Hom
import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
import WellDefinedMathlib.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlib.Mathlib.Data.Finsupp.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.Span.Defs
import WellDefinedMathlib.Mathlib.Order.OrderIsoNat
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Nilpotent.Exp`

Mirror of `Mathlib.RingTheory.Nilpotent.Exp` (see `old/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Nilpotent.Exp`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsNilpotent.exp.{u_1} {A : Type u_1} [Ring A] [Module ℚ A] (a : A) : A
--|   The exponential map on algebras, defined in analogy with the usual exponential series. It
--|   provides meaningful (non-junk) values for nilpotent elements.
declare_well_defined {A : Type*} [Ring A] [Module ℚ A] (a : A) :
    IsNilpotent.exp a if IsNilpotent a

/-! ## Tags of operations not declared in this module -/
