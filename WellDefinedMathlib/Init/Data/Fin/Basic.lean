module

public import Init.Data.Fin.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Div.Basic

/-!
# Well-definedness tags for `Init.Data.Fin.Basic`

The tags that can first be stated in `Init.Data.Fin.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Fin.ofNat (n : Nat) [NeZero n] (a : Nat) : Fin n
--|   Returns `a` modulo `n` as a `Fin n`.
--|
--|   The assumption `NeZero n` ensures that `Fin n` is nonempty.
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined (n : Nat) [NeZero n] (a : Nat) : Fin.ofNat n a if a < n

--| def Fin.add {n : Nat} : Fin n → Fin n → Fin n
--|   Addition modulo `n`, usually invoked via the `+` operator.
--|
--|   Examples:
--|   * `(2 : Fin 8) + (2 : Fin 8) = (4 : Fin 8)`
--|   * `(2 : Fin 3) + (2 : Fin 3) = (1 : Fin 3)`
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.add a b if a.val + b.val < n

--| def Fin.mul {n : Nat} : Fin n → Fin n → Fin n
--|   Multiplication modulo `n`, usually invoked via the `*` operator.
--|
--|   Examples:
--|   * `(2 : Fin 10) * (2 : Fin 10) = (4 : Fin 10)`
--|   * `(2 : Fin 10) * (7 : Fin 10) = (4 : Fin 10)`
--|   * `(3 : Fin 10) * (7 : Fin 10) = (1 : Fin 10)`
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.mul a b if a.val * b.val < n

--| def Fin.sub {n : Nat} : Fin n → Fin n → Fin n
--|   Subtraction modulo `n`, usually invoked via the `-` operator.
--|
--|   Examples:
--|   * `(5 : Fin 11) - (3 : Fin 11) = (2 : Fin 11)`
--|   * `(3 : Fin 11) - (5 : Fin 11) = (9 : Fin 11)`
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.sub a b if b ≤ a

--| def Fin.mod {n : Nat} : Fin n → Fin n → Fin n
--|   Modulus of bounded numbers, usually invoked via the `%` operator.
--|
--|   The resulting value is that computed by the `%` operator on `Nat`.
-- Questionable: `%` on the values, with the junk value `a % 0 = a`.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.mod a b if b.val ≠ 0

--| def Fin.div {n : Nat} : Fin n → Fin n → Fin n
--|   Division of bounded numbers, usually invoked via the `/` operator.
--|
--|   The resulting value is that computed by the `/` operator on `Nat`. In particular, the result
--|   of division by `0` is `0`.
--|
--|   Examples:
--|   * `(5 : Fin 10) / (2 : Fin 10) = (2 : Fin 10)`
--|   …
-- Questionable: `/` on the values, tagged like `Nat.div`.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.div a b if
    [b.val ∣ a.val, b.val ≠ 0]

--| def Fin.modn {n : Nat} : Fin n → Nat → Fin n
--|   Modulus of bounded numbers with respect to a `Nat`.
--|
--|   The resulting value is that computed by the `%` operator on `Nat`.
-- Questionable: `%` on the value, with the junk value `a % 0 = a`.
declare_well_defined {n : Nat} (a : Fin n) (m : Nat) : Fin.modn a m if m ≠ 0

--| def Fin.lor {n : Nat} : Fin n → Fin n → Fin n
--|   Bitwise or.
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.lor a b if a.val ||| b.val < n

--| def Fin.xor {n : Nat} : Fin n → Fin n → Fin n
--|   Bitwise xor (“exclusive or”).
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.xor a b if a.val ^^^ b.val < n

--| def Fin.shiftLeft {n : Nat} : Fin n → Fin n → Fin n
--|   Bitwise left shift of bounded numbers, with wraparound on overflow.
--|
--|   Examples:
--|   * `(1 : Fin 10) <<< (1 : Fin 10) = (2 : Fin 10)`
--|   * `(1 : Fin 10) <<< (3 : Fin 10) = (8 : Fin 10)`
--|   * `(1 : Fin 10) <<< (4 : Fin 10) = (6 : Fin 10)`
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (a b : Fin n) : Fin.shiftLeft a b if
    a.val <<< b.val < n

/-! ## Tags of operations not declared in this module -/
