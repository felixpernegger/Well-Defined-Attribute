module

public import Mathlib.Algebra.BigOperators.Expect
import all Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finprod
public import WellDefinedMathlib.Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Density

/-!
# Well-definedness tags for `Mathlib.Algebra.BigOperators.Expect`

Mirror of `Mathlib.Algebra.BigOperators.Expect` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Algebra.BigOperators.Expect`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Finset.expect.{u_1, u_4} {ι : Type u_1} {M : Type u_4} [AddCommMonoid M]
--|    [Module ℚ≥0 M] (s : Finset ι) (f : ι → M) : M
--|   Average of a function over a finset. If the finset is empty, this is equal to zero.
-- Questionable: the docstring documents `0` for the empty finset, which has no average.
declare_well_defined {ι M : Type*} [AddCommMonoid M] [Module NNRat M] (s : Finset ι)
    (f : ι → M) :
  Finset.expect s f if s.Nonempty

/-! ## Tags of operations not declared in this module -/
