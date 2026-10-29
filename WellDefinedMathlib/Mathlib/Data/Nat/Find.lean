module

public import Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.Find
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Set.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Find`

Mirror of `Mathlib.Data.Nat.Find` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Nat.Find`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.findX {p : ℕ → Prop} [DecidablePred p] (H : ∃ n, p n) :
--|    { n // p n ∧ ∀ m < n, ¬p m }
--|   Find the smallest `n` satisfying `p n`. Returns a subtype.
-- total

--| def Nat.find {p : ℕ → Prop} [DecidablePred p] (H : ∃ n, p n) : ℕ
--|   If `p` is a (decidable) predicate on `ℕ` and `hp : ∃ (n : ℕ), p n` is a proof that there
--|   exists some natural number satisfying `p`, then `Nat.find hp` is the smallest natural number
--|   satisfying `p`. Note that `Nat.find` is protected, meaning that you can't just write `find`,
--|   even if the `Nat` namespace is open.
--|
--|   The API for `Nat.find` is:
--|
--|   …
-- total

--| def Nat.findGreatest (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
--|   `Nat.findGreatest P n` is the largest `i ≤ n` such that `P i` holds, or `0` if no such `i`
--|   exists
-- Questionable: `0` if no `i ≤ n` satisfies `P` is documented, but `P 0` need not hold.
declare_well_defined (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
  Nat.findGreatest P n if ∃ i ≤ n, P i

/-! ## Tags of operations not declared in this module -/
