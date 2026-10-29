module

public import Mathlib.Data.Nat.Bits
import all Mathlib.Data.Nat.Bits
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.List.Defs

/-!
# Well-definedness tags for `Mathlib.Data.Nat.Bits`

Mirror of `Mathlib.Data.Nat.Bits` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Mathlib.Data.Nat.Bits`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.boddDiv2 : ℕ → Bool × ℕ
--|   `boddDiv2 n` returns a 2-tuple of type `(Bool, Nat)` where the `Bool` value indicates whether
--|   `n` is odd or not and the `Nat` value returns `⌊n/2⌋`
-- total

--| def Nat.div2 (n : ℕ) : ℕ
--|   `div2 n = ⌊n/2⌋` the greatest integer smaller than `n/2`
-- total

--| def Nat.bodd (n : ℕ) : Bool
--|   `bodd n` returns `true` if `n` is odd
-- total

--| def Nat.shiftLeft' (b : Bool) (m : ℕ) : ℕ → ℕ
--|   `shiftLeft' b m n` performs a left shift of `m` `n` times and adds the bit `b` as the least
--|   significant bit each time. Returns the corresponding natural number
-- total

--| def Nat.size : ℕ → ℕ
--|   `size n` : Returns the size of a natural number in bits i.e. the length of its binary
--|   representation
-- total

--| def Nat.bits : ℕ → List Bool
--|   `bits n` returns a list of Bools which correspond to the binary representation of n, where the
--|   head of the list represents the least significant bit
-- total

--| def Nat.ldiff : ℕ → ℕ → ℕ
--|   `ldiff a b` performs bitwise set difference. For each corresponding pair of bits taken as
--|   Booleans, say `aᵢ` and `bᵢ`, it applies the Boolean operation `aᵢ ∧ ¬bᵢ` to obtain the `iᵗʰ`
--|   bit of the result.
-- total

/-! ## Tags of operations not declared in this module -/
