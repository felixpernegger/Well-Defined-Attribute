module

public import Mathlib.Data.EReal.Inv
import all Mathlib.Data.EReal.Inv
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import WellDefinedMathlib.Mathlib.Data.EReal.Operations
public import WellDefinedMathlib.Mathlib.Data.Finset.Lattice.Fold
public import WellDefinedMathlib.Mathlib.Data.Finset.Prod
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.Data.EReal.Inv`

Mirror of `Mathlib.Data.EReal.Inv` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.EReal.Inv`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def EReal.abs : EReal → ENNReal
--|   The absolute value from `EReal` to `ℝ≥0∞`, mapping `⊥` and `⊤` to `⊤` and a real `x` to `|x|`.
-- `⊤` for `±∞` is the honest absolute value in `ℝ≥0∞`.
-- total

--| instance EReal.instCommMonoidWithZero : CommMonoidWithZero EReal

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

--| instance EReal.instInv : Inv EReal

--| instance EReal.instDivInvMonoid : DivInvMonoid EReal

--| instance EReal.instDivInvOneMonoid : DivInvOneMonoid EReal

/-! ## Tags of operations not declared in this module -/

-- Questionable: `a / 0 = 0` (via `0⁻¹ = 0`) and `±∞ / ±∞ = 0` (via `(±∞)⁻¹ = 0`) follow from
-- the documented `inv`, but they are no quotients.
declare_well_defined (a b : EReal) : a / b if [b ≠ 0, a = ⊤ ∨ a = ⊥ → b ≠ ⊤ ∧ b ≠ ⊥]
