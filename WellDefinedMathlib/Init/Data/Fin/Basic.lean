module

public import Init.Data.Fin.Basic
import all Init.Data.Fin.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Bitwise.Basic

/-!
# Well-definedness tags for `Init.Data.Fin.Basic`

Mirror of `Init.Data.Fin.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Fin.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Fin.coeToNat {n : Nat} : CoeOut (Fin n) Nat

--| def Fin.elim0.{u} {α : Sort u} : Fin 0 → α
--|   The type `Fin 0` is uninhabited, so it can be used to derive any result whatsoever.
--|
--|   This is similar to `Empty.elim`. It can be thought of as a compiler-checked assertion that a
--|   code path is unreachable, or a logical contradiction from which `False` and thus anything else
--|   could be derived.
-- total

--| def Fin.succ {n : Nat} : Fin n → Fin (n + 1)
--|   The successor, with an increased bound.
--|
--|   This differs from adding `1`, which instead wraps around.
--|
--|   Examples:
--|   * `(2 : Fin 3).succ = (3 : Fin 4)`
--|   * `(2 : Fin 3) + 1 = (0 : Fin 3)`
-- total

--| def Fin.ofNat (n : Nat) [NeZero n] (a : Nat) : Fin n
--|   Returns `a` modulo `n` as a `Fin n`.
--|
--|   The assumption `NeZero n` ensures that `Fin n` is nonempty.
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined (n : Nat) [NeZero n] (a : Nat) : Fin.ofNat n a if a < n

--| def Fin.toNat {n : Nat} (i : Fin n) : Nat
--|   Extracts the underlying `Nat` value.
--|
--|   This function is a synonym for `Fin.val`, which is the simp normal form. `Fin.val` is also a
--|   coercion, so values of type `Fin n` are automatically converted to `Nat`s as needed.
-- total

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

--| def Fin.land {n : Nat} : Fin n → Fin n → Fin n
--|   Bitwise and.
-- total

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

--| def Fin.shiftRight {n : Nat} : Fin n → Fin n → Fin n
--|   Bitwise right shift of bounded numbers.
--|
--|   This operator corresponds to logical rather than arithmetic bit shifting. The new bits are
--|   always `0`.
--|
--|   Examples:
--|   * `(15 : Fin 16) >>> (1 : Fin 16) = (7 : Fin 16)`
--|   …
-- total

--| instance Fin.instAdd {n : Nat} : Add (Fin n)

--| instance Fin.instSub {n : Nat} : Sub (Fin n)

--| instance Fin.instMul {n : Nat} : Mul (Fin n)

--| instance Fin.instMod {n : Nat} : Mod (Fin n)

--| instance Fin.instDiv {n : Nat} : Div (Fin n)

--| instance Fin.instAndOp {n : Nat} : AndOp (Fin n)

--| instance Fin.instOrOp {n : Nat} : OrOp (Fin n)

--| instance Fin.instXorOp {n : Nat} : XorOp (Fin n)

--| instance Fin.instShiftLeft {n : Nat} : ShiftLeft (Fin n)

--| instance Fin.instShiftRight {n : Nat} : ShiftRight (Fin n)

--| instance Fin.instOfNat {n : Nat} [NeZero n] {i : Nat} : OfNat (Fin n) i

--| instance Fin.neg (n : Nat) : Neg (Fin n)

--| def Fin.last (n : Nat) : Fin (n + 1)
--|   The greatest value of `Fin (n+1)`, namely `n`.
--|
--|   Examples:
--|   * `Fin.last 4 = (4 : Fin 5)`
--|   * `(Fin.last 0).val = (0 : Nat)`
-- total

--| def Fin.castLT {n m : Nat} (i : Fin m) (h : ↑i < n) : Fin n
--|   Replaces the bound with another that is suitable for the value.
--|
--|   The proof embedded in `i` can be used to cast to a larger bound even if the concrete value is
--|   not known.
--|
--|   Examples:
--|   ```lean example
--|   …
-- total

--| def Fin.castLE {n m : Nat} (h : n ≤ m) (i : Fin n) : Fin m
--|   Coarsens a bound to one at least as large.
--|
--|   See also `Fin.castAdd` for a version that represents the larger bound with addition rather
--|   than an explicit inequality proof.
-- total

--| def Fin.cast {n m : Nat} (eq : n = m) (i : Fin n) : Fin m
--|   Uses a proof that two bounds are equal to allow a value bounded by one to be used with the
--|   other.
--|
--|   In other words, when `eq : n = m`, `Fin.cast eq i` converts `i : Fin n` into a `Fin m`.
-- total

--| def Fin.castAdd {n : Nat} (m : Nat) : Fin n → Fin (n + m)
--|   Coarsens a bound to one at least as large.
--|
--|   See also `Fin.natAdd` and `Fin.addNat` for addition functions that increase the bound, and
--|   `Fin.castLE` for a version that uses an explicit inequality proof.
-- total

--| def Fin.castSucc {n : Nat} : Fin n → Fin (n + 1)
--|   Coarsens a bound by one.
-- total

--| def Fin.addNat {n : Nat} (i : Fin n) (m : Nat) : Fin (n + m)
--|   Adds a natural number to a `Fin`, increasing the bound.
--|
--|   This is a generalization of `Fin.succ`.
--|
--|   `Fin.natAdd` is a version of this function that takes its `Nat` parameter first.
--|
--|   Examples:
--|   …
-- total

--| def Fin.natAdd {m : Nat} (n : Nat) (i : Fin m) : Fin (n + m)
--|   Adds a natural number to a `Fin`, increasing the bound.
--|
--|   This is a generalization of `Fin.succ`.
--|
--|   `Fin.addNat` is a version of this function that takes its `Nat` parameter second.
--|
--|   Examples:
--|   …
-- total

--| def Fin.rev {n : Nat} (i : Fin n) : Fin n
--|   Replaces a value with its difference from the largest value in the type.
--|
--|   Considering the values of `Fin n` as a sequence `0`, `1`, …, `n-2`, `n-1`, `Fin.rev` finds the
--|   corresponding element of the reversed sequence. In other words, it maps `0` to `n-1`, `1` to
--|   `n-2`, ..., and `n-1` to `0`.
--|
--|   Examples:
--|   …
-- total

--| def Fin.subNat {n : Nat} (m : Nat) (i : Fin (n + m)) (h : m ≤ ↑i) : Fin n
--|   Subtraction of a natural number from a `Fin`, with the bound narrowed.
--|
--|   This is a generalization of `Fin.pred`. It is guaranteed to not underflow or wrap around.
--|
--|   Examples:
--|   * `(5 : Fin 9).subNat 2 (by decide) = (3 : Fin 7)`
--|   * `(5 : Fin 9).subNat 0 (by decide) = (5 : Fin 9)`
--|   * `(3 : Fin 9).subNat 3 (by decide) = (0 : Fin 6)`
-- total

--| def Fin.pred {n : Nat} (i : Fin (n + 1)) (h : i ≠ 0) : Fin n
--|   The predecessor of a non-zero element of `Fin (n+1)`, with the bound decreased.
--|
--|   Examples:
--|   * `(4 : Fin 8).pred (by decide) = (3 : Fin 7)`
--|   * `(1 : Fin 2).pred (by decide) = (0 : Fin 1)`
-- total

/-! ## Tags of operations not declared in this module -/
