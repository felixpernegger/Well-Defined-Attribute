module

public import Init.Data.Nat.Lemmas
import all Init.Data.Nat.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Nat.Gcd
public import WellDefinedMathlib.Init.Data.Nat.Log2
public import WellDefinedMathlib.Init.Data.Prod

/-!
# Well-definedness tags for `Init.Data.Nat.Lemmas`

Mirror of `Init.Data.Nat.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Lemmas`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.allLTTR (n : Nat) (f : (i : Nat) → i < n → Bool) : Bool
--|   Tail-recursive `Bool` loop: `true` iff `f i h` holds for every `i < n` (short-circuits on the
--|   first `false`). Used at runtime by `decidableBallLT` via `@[csimp]`.
-- total

--| def Nat.anyLTTR (n : Nat) (f : (i : Nat) → i < n → Bool) : Bool
--|   Tail-recursive `Bool` loop: `true` iff `f i h` holds for some `i < n` (short-circuits on the
--|   first `true`). Used at runtime by `decidableExistsLT`/`'` via `@[csimp]`.
-- total

--| def Nat.decidableBallLTTR (n : Nat) (P : (k : Nat) → k < n → Prop)
--|    [(n_1 : Nat) → (h : n_1 < n) → Decidable (P n_1 h)] :
--|    Decidable (∀ (n_1 : Nat) (h : n_1 < n), P n_1 h)
--|   Tail-recursive runtime replacement for `decidableBallLT`.
-- total

--| def Nat.decidableExistsLTTR {p : Nat → Prop} [DecidablePred p] (n : Nat) :
--|    Decidable (∃ m, m < n ∧ p m)
--|   Tail-recursive runtime replacement for `decidableExistsLT`.
-- total

--| def Nat.decidableExistsLT'TR {k : Nat} {p : (m : Nat) → m < k → Prop}
--|    [(m : Nat) → (h : m < k) → Decidable (p m h)] : Decidable (∃ m h, p m h)
--|   Tail-recursive runtime replacement for `decidableExistsLT'`.
-- total

/-! ## Tags of operations not declared in this module -/
