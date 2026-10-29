module

public import Mathlib.RingTheory.Nilpotent.Exp
import all Mathlib.RingTheory.Nilpotent.Exp
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Defs

/-!
# Well-definedness tags for `Mathlib.RingTheory.Nilpotent.Exp`

Mirror of `Mathlib.RingTheory.Nilpotent.Exp` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Nilpotent.Exp`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def IsNilpotent.exp.{u_1} {A : Type u_1} [Ring A] [Module ℚ A] (a : A) : A
--|   The exponential map on algebras, defined in analogy with the usual exponential series. It
--|   provides meaningful (non-junk) values for nilpotent elements.
declare_well_defined {A : Type*} [Ring A] [Module ℚ A] (a : A) :
    IsNilpotent.exp a if IsNilpotent a by
  · intro x _
    exact_mod_cast Nat.factorial_ne_zero x

/-! ## Tags of operations not declared in this module -/
