module

public import Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Well-definedness tags for `Mathlib.Algebra.GroupWithZero.WithZero`

The tags that can first be stated in `Mathlib.Algebra.GroupWithZero.WithZero` (see
`scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def WithZero.log.{u_4} {M : Type u_4} [AddMonoid M] (x : WithZero (Multiplicative M)) : M
--|   The logarithm as a function `Mᵐ⁰ → M` with junk value `log 0 = 0`.
declare_well_defined {M : Type*} [AddMonoid M] (x : WithZero (Multiplicative M)) :
    WithZero.log x if x ≠ 0

/-! ## Tags of operations not declared in this module -/
