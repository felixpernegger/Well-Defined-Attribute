module

public import Init.Data.Fin.Lemmas
import all Init.Data.Fin.Lemmas
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.PowMod

/-!
# Well-definedness tags for `Init.Data.Fin.Lemmas`

Mirror of `Init.Data.Fin.Lemmas` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Fin.Lemmas`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Fin.NatCast.instNatCast (n : Nat) [NeZero n] : NatCast (Fin n)
--|   This is not a global instance, but may be activated locally via `open Fin.NatCast in ...`.
--|
--|   This is not an instance because the `binop%` elaborator assumes that there are no non-trivial
--|   coercion loops, but this introduces a coercion from `Nat` to `Fin n` and back.
--|
--|   Non-trivial loops lead to undesirable and counterintuitive elaboration behavior. For example,
--|   for `x : Fin k` and `n : Nat`, it causes `x < n` to be elaborated as `x < ↑n` rather than `↑x
--|   < n`, silently introducing wraparound arithmetic.
-- Its cast is `Fin.ofNat`, which is tagged.
-- total

--| def Fin.intCast {n : Nat} [NeZero n] (a : Int) : Fin n
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} [NeZero n] (a : Int) : (Fin.intCast a : Fin n) if
    [0 ≤ a, a < (n : Int)]

--| def Fin.IntCast.instIntCast (n : Nat) [NeZero n] : IntCast (Fin n)
--|   This is not a global instance, but may be activated locally via `open Fin.IntCast in ...`.
--|
--|   See the doc-string for `Fin.NatCast.instNatCast` for more details.
-- Its cast is `Fin.intCast`, which is tagged.
-- total

--| def Fin.succRec.{u_1} {motive : (n : Nat) → Fin n → Sort u_1}
--|    (zero : (n : Nat) → motive n.succ 0)
--|    (succ : (n : Nat) → (i : Fin n) → motive n i → motive n.succ i.succ) {n : Nat}
--|    (i : Fin n) : motive n i
--|   An induction principle for `Fin` that considers a given `i : Fin n` as given by a sequence of
--|   `i` applications of `Fin.succ`.
--|
--|   The cases in the induction are:
--|   * `zero` demonstrates the motive for `(0 : Fin (n + 1))` for all bounds `n`
--|   * `succ` demonstrates the motive for `Fin.succ` applied to an arbitrary `Fin` for an arbitrary
--|   bound `n`
--|   …
-- total

--| def Fin.succRecOn.{u_1} {n : Nat} (i : Fin n) {motive : (n : Nat) → Fin n → Sort u_1}
--|    (zero : (n : Nat) → motive (n + 1) 0)
--|    (succ : (n : Nat) → (i : Fin n) → motive n i → motive n.succ i.succ) : motive n i
--|   An induction principle for `Fin` that considers a given `i : Fin n` as given by a sequence of
--|   `i` applications of `Fin.succ`.
--|
--|   The cases in the induction are:
--|   * `zero` demonstrates the motive for `(0 : Fin (n + 1))` for all bounds `n`
--|   * `succ` demonstrates the motive for `Fin.succ` applied to an arbitrary `Fin` for an arbitrary
--|   bound `n`
--|   …
-- total

--| def Fin.induction.{u_1} {n : Nat} {motive : Fin (n + 1) → Sort u_1} (zero : motive 0)
--|    (succ : (i : Fin n) → motive i.castSucc → motive i.succ) (i : Fin (n + 1)) :
--|    motive i
--|   Proves a statement by induction on the underlying `Nat` value in a `Fin (n + 1)`.
--|
--|   For the induction:
--|   * `zero` is the base case, demonstrating `motive 0`.
--|   * `succ` is the inductive step, assuming the motive for `i : Fin n` (lifted to `Fin (n + 1)`
--|   with `Fin.castSucc`) and demonstrating it for `i.succ`.
--|
--|   …
-- total

--| def Fin.induction.go.{u_1} {n : Nat} {motive : Fin (n + 1) → Sort u_1} (zero : motive 0)
--|    (succ : (i : Fin n) → motive i.castSucc → motive i.succ) (i : Nat)
--|    (hi : i < n + 1) : motive ⟨i, hi⟩
-- total

--| def Fin.inductionOn.{u_1} {n : Nat} (i : Fin (n + 1)) {motive : Fin (n + 1) → Sort u_1}
--|    (zero : motive 0) (succ : (i : Fin n) → motive i.castSucc → motive i.succ) :
--|    motive i
--|   Proves a statement by induction on the underlying `Nat` value in a `Fin (n + 1)`.
--|
--|   For the induction:
--|   * `zero` is the base case, demonstrating `motive 0`.
--|   * `succ` is the inductive step, assuming the motive for `i : Fin n` (lifted to `Fin (n + 1)`
--|   with `Fin.castSucc`) and demonstrating it for `i.succ`.
--|
--|   …
-- total

--| def Fin.cases.{u_1} {n : Nat} {motive : Fin (n + 1) → Sort u_1} (zero : motive 0)
--|    (succ : (i : Fin n) → motive i.succ) (i : Fin (n + 1)) : motive i
--|   Proves a statement by cases on the underlying `Nat` value in a `Fin (n + 1)`.
--|
--|   The two cases are:
--|   * `zero`, used when the value is of the form `(0 : Fin (n + 1))`
--|   * `succ`, used when the value is of the form `(j : Fin n).succ`
--|
--|   The corresponding induction principle is `Fin.induction`.
-- total

--| def Fin.reverseInduction.{u_1} {n : Nat} {motive : Fin (n + 1) → Sort u_1}
--|    (last : motive (Fin.last n))
--|    (cast : (i : Fin n) → motive i.succ → motive i.castSucc) (i : Fin (n + 1)) :
--|    motive i
--|   Proves a statement by reverse induction on the underlying `Nat` value in a `Fin (n + 1)`.
--|
--|   For the induction:
--|   * `last` is the base case, demonstrating `motive (Fin.last n)`.
--|   * `cast` is the inductive step, assuming the motive for `(j : Fin n).succ` and demonstrating
--|   it for the predecessor `j.castSucc`.
--|
--|   `Fin.induction` is the non-reverse induction principle.
-- total

--| def Fin.reverseInduction.go.{u_1} {n : Nat} {motive : Fin (n + 1) → Sort u_1}
--|    (cast : (i : Fin n) → motive i.succ → motive i.castSucc) (i : Fin (n + 1)) (j : Nat)
--|    (h : j < n + 1) (h2 : ↑i ≤ j) (x : motive ⟨j, h⟩) : motive i
-- total

--| def Fin.lastCases.{u_1} {n : Nat} {motive : Fin (n + 1) → Sort u_1}
--|    (last : motive (Fin.last n)) (cast : (i : Fin n) → motive i.castSucc)
--|    (i : Fin (n + 1)) : motive i
--|   Proves a statement by cases on the underlying `Nat` value in a `Fin (n + 1)`, checking whether
--|   the value is the greatest representable or a predecessor of some other.
--|
--|   The two cases are:
--|   * `last`, used when the value is `Fin.last n`
--|   * `cast`, used when the value is of the form `(j : Fin n).succ`
--|
--|   The corresponding induction principle is `Fin.reverseInduction`.
-- total

--| def Fin.addCases.{u} {m n : Nat} {motive : Fin (m + n) → Sort u}
--|    (left : (i : Fin m) → motive (Fin.castAdd n i))
--|    (right : (i : Fin n) → motive (Fin.natAdd m i)) (i : Fin (m + n)) : motive i
--|   A case analysis operator for `i : Fin (m + n)` that separately handles the cases where `i < m`
--|   and where `m ≤ i < m + n`.
--|
--|   The first case, where `i < m`, is handled by `left`. In this case, `i` can be represented as
--|   `Fin.castAdd n (j : Fin m)`.
--|
--|   The second case, where `m ≤ i < m + n`, is handled by `right`. In this case, `i` can be
--|   represented as `Fin.natAdd m (j : Fin n)`.
-- total

--| def Fin.npow {n : Nat} (x : Fin n) (y : Nat) : Fin n
--|   Exponentiation on `Fin n`, computed by modular exponentiation so that the full power `x.val ^
--|   y` is never formed.
-- Questionable: wraps around modulo `n` (documented); the junk is the wrap-around.
declare_well_defined {n : Nat} (x : Fin n) (y : Nat) : Fin.npow x y if
    x.val ^ y < n

--| instance Fin.instNatPow {n : Nat} : NatPow (Fin n)

/-! ## Tags of operations not declared in this module -/
