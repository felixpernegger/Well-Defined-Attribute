module

public import Init.Data.Cast
import all Init.Data.Cast
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Data.Cast`

Mirror of `Init.Data.Cast` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Cast`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance instNatCastNat : NatCast Nat

--| def Nat.cast.{u} {R : Type u} [NatCast R] : Nat → R
--|   The canonical homomorphism `Nat → R`. In most use cases, the target type will have a
--|   (semi)ring structure, and this homomorphism should be a (semi)ring homomorphism.
--|
--|   `NatCast` and `IntCast` exist to allow different libraries with their own types that can be
--|   notated as natural numbers to have consistent `simp` normal forms without needing to create
--|   coercion simplification sets that are aware of all combinations. Libraries should make it easy
--|   to work with `NatCast` where possible. For instance, in Mathlib there will be such a
--|   …
-- total

--| instance instCoeTailNatOfNatCast.{u_1} {R : Type u_1} [NatCast R] : CoeTail Nat R

--| instance instCoeHTCTNatOfNatCast.{u_1} {R : Type u_1} [NatCast R] : CoeHTCT Nat R

/-! ## Tags of operations not declared in this module -/
