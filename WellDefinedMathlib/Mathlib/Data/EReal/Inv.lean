module

public import Mathlib.Data.EReal.Inv
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations

/-!
# Well-definedness tags for `Mathlib.Data.EReal.Inv`

The tags that can first be stated in `Mathlib.Data.EReal.Inv` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def EReal.inv : EReal → EReal
--|   Multiplicative inverse of an `EReal`. We choose `0⁻¹ = 0` to guarantee several good
--|   properties, for instance `(a * b)⁻¹ = a⁻¹ * b⁻¹`.
-- Questionable: `0⁻¹ = 0` is documented (for good algebraic properties), but `0`
-- has no inverse; `(±∞)⁻¹ = 0` is the honest limit.
declare_well_defined (a : EReal) : EReal.inv a if a ≠ 0 by
  · intro hx
    subst hx
    apply h_wd
    rw [h]
    rfl

/-! ## Tags of operations not declared in this module -/

-- Questionable: `a / 0 = 0` (via `0⁻¹ = 0`) and `±∞ / ±∞ = 0` (via `(±∞)⁻¹ = 0`) follow from
-- the documented `inv`, but they are no quotients.
declare_well_defined (a b : EReal) : a / b if [b ≠ 0, a = ⊤ ∨ a = ⊥ → b ≠ ⊤ ∧ b ≠ ⊥]
