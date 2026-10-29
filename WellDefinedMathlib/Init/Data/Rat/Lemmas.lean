module

public import Init.Data.Rat.Lemmas
import all Init.Data.Rat.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Int.Gcd
public import WellDefinedMathlib.Init.Data.Rat.Basic

/-!
# Well-definedness tags for `Init.Data.Rat.Lemmas`

Mirror of `Init.Data.Rat.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Rat.Lemmas`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Rat.numDenCasesOn.{u} {C : Rat → Sort u} (a : Rat) :
--|    ((n : Int) → (d : Nat) → 0 < d → n.natAbs.Coprime d → C (Rat.divInt n ↑d)) → C a
--|   Define a (dependent) function or prove `∀ r : Rat, p r` by dealing with rational numbers of
--|   the form `n /. d` with `0 < d` and coprime `n`, `d`.
-- total

--| def Rat.numDenCasesOn'.{u} {C : Rat → Sort u} (a : Rat)
--|    (H : (n : Int) → (d : Nat) → d ≠ 0 → C (Rat.divInt n ↑d)) : C a
--|   Define a (dependent) function or prove `∀ r : Rat, p r` by dealing with rational numbers of
--|   the form `n /. d` with `d ≠ 0`.
-- total

--| def Rat.numDenCasesOn''.{u} {C : Rat → Sort u} (a : Rat)
--|    (H :
--|      (n : Int) →
--|        (d : Nat) →
--|          (nz : d ≠ 0) →
--|            (red : n.natAbs.Coprime d) →
--|              C { num := n, den := d, den_nz := nz, reduced := red }) :
--|    C a
--|   Define a (dependent) function or prove `∀ r : Rat, p r` by dealing with rational numbers of
--|   the form `mk' n d` with `d ≠ 0`.
-- total

/-! ## Tags of operations not declared in this module -/
