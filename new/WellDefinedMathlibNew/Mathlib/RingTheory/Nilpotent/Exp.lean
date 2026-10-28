import Mathlib.RingTheory.Nilpotent.Exp
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Algebra.Subalgebra.Lattice
import WellDefinedMathlibNew.Mathlib.Data.Fin.VecNotation
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Nilpotent.Exp`

Mirror of `Mathlib.RingTheory.Nilpotent.Exp` (see `new/scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Nilpotent.Exp`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def IsNilpotent.exp.{u_1} {A : Type u_1} [Ring A] [Module ℚ A] (a : A) : A
--|   The exponential map on algebras, defined in analogy with the usual exponential series. It
--|   provides meaningful (non-junk) values for nilpotent elements.
declare_well_defined trusted {A : Type*} [Ring A] [Module ℚ A] (a : A) :
    IsNilpotent.exp a if IsNilpotent a

/-! ## Tags of operations not declared in this module -/
