module

public import Init.Data.Range.Basic
import all Init.Data.Range.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Nat.Gcd

/-!
# Well-definedness tags for `Init.Data.Range.Basic`

Mirror of `Init.Data.Range.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Range.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Std.Legacy.instMembershipNatRange : Membership Nat Std.Legacy.Range

--| def Std.Legacy.Range.size (r : Std.Legacy.Range) : Nat
--|   The number of elements in the range.
-- total

--| def Std.Legacy.Range.forIn'.{u_1, u_2} {m : Type u_1 → Type u_2} {β : Type u_1} [Monad m]
--|    (range : Std.Legacy.Range) (init : β)
--|    (f : (i : Nat) → i ∈ range → β → m (ForInStep β)) : m β
-- skip: monadic

--| instance Std.Legacy.Range.instForIn'NatInferInstanceMembershipOfMonad.{u_1, u_2}
--|    {m : Type u_1 → Type u_2} [Monad m] : ForIn' m Std.Legacy.Range Nat inferInstance

--| def Std.Legacy.Range.forM.{u_1, u_2} {m : Type u_1 → Type u_2} [Monad m]
--|    (range : Std.Legacy.Range) (f : Nat → m PUnit) : m PUnit
-- skip: monadic

--| instance Std.Legacy.Range.instForMNatOfMonad.{u_1, u_2} {m : Type u_1 → Type u_2} [Monad m] :
--|    ForM m Std.Legacy.Range Nat

/-! ## Tags of operations not declared in this module -/
