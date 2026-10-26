import Mathlib.Data.Nat.Nth
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Data.Finset.Sort
import WellDefinedMathlibNew.Mathlib.Data.Nat.Count
import WellDefinedMathlibNew.Mathlib.Order.OrderIsoNat
import WellDefinedMathlibNew.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Nth`

Mirror of `Mathlib.Data.Nat.Nth` (see `old/scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Nat.Nth`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Nat.nth (p : ℕ → Prop) (n : ℕ) : ℕ
--|   Find the `n`-th natural number satisfying `p` (indexed from `0`, so `nth p 0` is the first
--|   natural number satisfying `p`), or `0` if there is no such number. See also
--|   `Subtype.orderIsoOfNat` for the order isomorphism with ℕ when `p` is infinitely often true.

--| def Nat.giCountNth {p : ℕ → Prop} [DecidablePred p] (hp : (Set.ofPred p).Infinite) :
--|    GaloisInsertion (Nat.count p) (Nat.nth p)
--|   If a predicate `p : ℕ → Prop` is true for infinitely many numbers, then `Nat.count p` and
--|   `Nat.nth p` form a Galois insertion.
-- total

/-! ## Tags of operations not declared in this module -/
