module

public import Init.Data.Nat.Bitwise.Lemmas
import all Init.Data.Nat.Bitwise.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Lemmas

/-!
# Well-definedness tags for `Init.Data.Nat.Bitwise.Lemmas`

Mirror of `Init.Data.Nat.Bitwise.Lemmas` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Nat.Bitwise.Lemmas`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.div2Induction.{u} {motive : Nat → Sort u} (n : Nat)
--|    (ind : (n : Nat) → (n > 0 → motive (n / 2)) → motive n) : motive n
--|   An induction principle for the natural numbers with two cases:
--|   * `n = 0`, and the motive is satisfied for `0`
--|   * `n > 0`, and the motive should be satisfied for `n` on the assumption that it is satisfied
--|   for `n / 2`.
-- total

/-! ## Tags of operations not declared in this module -/
