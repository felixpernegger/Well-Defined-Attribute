module

public import Mathlib.Data.Nat.Count
import all Mathlib.Data.Nat.Count
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Fintype.Card

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Count`

Mirror of `Mathlib.Data.Nat.Count` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Nat.Count`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.count (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : ℕ
--|   Count the number of naturals `k < n` satisfying `p k`.
-- total

--| def Nat.CountSet.fintype (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
--|    Fintype { i // i < n ∧ p i }
--|   A fintype instance for the set relevant to `Nat.count`. Locally an instance in scope `count`
-- total

/-! ## Tags of operations not declared in this module -/
