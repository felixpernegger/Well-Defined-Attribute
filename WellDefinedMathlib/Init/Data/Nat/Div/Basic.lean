module

public import Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Div.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Basic

/-!
# Well-definedness tags for `Init.Data.Nat.Div.Basic`

Mirror of `Init.Data.Nat.Div.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Nat.Div.Basic`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Nat.instDvd : Dvd Nat

--| def Nat.div.inductionOn.{u} {motive : Nat → Nat → Sort u} (x y : Nat)
--|    (ind : (x y : Nat) → 0 < y ∧ y ≤ x → motive (x - y) y → motive x y)
--|    (base : (x y : Nat) → ¬(0 < y ∧ y ≤ x) → motive x y) : motive x y
--|   An induction principle customized for reasoning about the recursion pattern of natural number
--|   division by iterated subtraction.
-- total

--| def Nat.divExact (x y : Nat) (h : y ∣ x) : Nat
--|   Division of two divisible natural numbers. Division by `0` returns `0`.
--|
--|   This operation uses an optimized implementation, specialized for two divisible natural
--|   numbers.
--|
--|   This function is overridden at runtime with an efficient implementation. This definition is
--|   the logical model.
--|   …
-- `x / 0 = 0` for `x = 0`; `0 / 0` is junk.
declare_well_defined (x y : Nat) (h : y ∣ x) : Nat.divExact x y h if y ≠ 0

--| def Nat.mod.inductionOn.{u} {motive : Nat → Nat → Sort u} (x y : Nat)
--|    (ind : (x y : Nat) → 0 < y ∧ y ≤ x → motive (x - y) y → motive x y)
--|    (base : (x y : Nat) → ¬(0 < y ∧ y ≤ x) → motive x y) : motive x y
--|   An induction principle customized for reasoning about the recursion pattern of `Nat.mod`.
-- total

/-! ## Tags of operations not declared in this module -/

-- `Nat.div` is declared in `Init.Prelude`, but `∣` only here.
-- Questionable: rounding down and `a / 0 = 0` are documented, but only exact division is the
-- quotient.
declare_well_defined (a b : Nat) : Nat.div a b if [b ∣ a, b ≠ 0]
