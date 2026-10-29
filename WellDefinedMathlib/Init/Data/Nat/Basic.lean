module

public import Init.Data.Nat.Basic
import all Init.Data.Nat.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Core

/-!
# Well-definedness tags for `Init.Data.Nat.Basic`

Mirror of `Init.Data.Nat.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.recCompiled.{u} {motive : Nat → Sort u} (zero : motive Nat.zero)
--|    (succ : (n : Nat) → motive n → motive n.succ) (t : Nat) : motive t
--|   Compiled version of `Nat.rec` so that we can define `Nat.recAux` to be defeq to `Nat.rec`.
--|   This is working around the fact that the compiler does not currently support recursors.
-- skip: compiler implementation of `Nat.rec`

--| abbrev Nat.recAux.{u} {motive : Nat → Sort u} (zero : motive 0)
--|    (succ : (n : Nat) → motive n → motive (n + 1)) (t : Nat) : motive t
--|   A recursor for `Nat` that uses the notations `0` for `Nat.zero` and `n + 1` for `Nat.succ`.
--|
--|   It is otherwise identical to the default recursor `Nat.rec`. It is used by the `induction`
--|   tactic by default for `Nat`.
-- total

--| abbrev Nat.casesAuxOn.{u} {motive : Nat → Sort u} (t : Nat) (zero : motive 0)
--|    (succ : (n : Nat) → motive (n + 1)) : motive t
--|   A case analysis principle for `Nat` that uses the notations `0` for `Nat.zero` and `n + 1` for
--|   `Nat.succ`.
--|
--|   It is otherwise identical to the default recursor `Nat.casesOn`. It is used as the default
--|   `Nat` case analysis principle for `Nat` by the `cases` tactic.
-- total

--| def Nat.repeat.{u} {α : Type u} (f : α → α) (n : Nat) (a : α) : α
--|   Applies a function to a starting value the specified number of times.
--|
--|   In other words, `f` is iterated `n` times on `a`.
--|
--|   Examples:
--|   * `Nat.repeat f 3 a = f <| f <| f <| a`
--|   * `Nat.repeat (· ++ "!") 4 "Hello" = "Hello!!!!"`
-- total

--| def Nat.repeatTR.{u} {α : Type u} (f : α → α) (n : Nat) (a : α) : α
--|   Applies a function to a starting value the specified number of times.
--|
--|   In other words, `f` is iterated `n` times on `a`.
--|
--|   This is a tail-recursive version of `Nat.repeat` that's used at runtime.
--|
--|   Examples:
--|   …
-- total

--| def Nat.blt (a b : Nat) : Bool
--|   The Boolean less-than comparison on natural numbers.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
--|
--|   Examples:
--|   * `Nat.blt 2 5 = true`
--|   …
-- total

--| instance Nat.instTransLt :
--|    Trans (fun x1 x2 ↦ x1 < x2) (fun x1 x2 ↦ x1 < x2) fun x1 x2 ↦ x1 < x2

--| instance Nat.instTransLe :
--|    Trans (fun x1 x2 ↦ x1 ≤ x2) (fun x1 x2 ↦ x1 ≤ x2) fun x1 x2 ↦ x1 ≤ x2

--| instance Nat.instTransLtLe :
--|    Trans (fun x1 x2 ↦ x1 < x2) (fun x1 x2 ↦ x1 ≤ x2) fun x1 x2 ↦ x1 < x2

--| instance Nat.instTransLeLt :
--|    Trans (fun x1 x2 ↦ x1 ≤ x2) (fun x1 x2 ↦ x1 < x2) fun x1 x2 ↦ x1 < x2

--| abbrev Nat.min (n m : Nat) : Nat
--|   Returns the lesser of two natural numbers. Usually accessed via `Min.min`.
--|
--|   Returns `n` if `n ≤ m`, or `m` if `m ≤ n`.
--|
--|   Examples:
--|   * `min 0 5 = 0`
--|   * `min 4 5 = 4`
--|   …
-- total

--| instance Nat.instMax : Max Nat

--| abbrev Nat.max (n m : Nat) : Nat
--|   Returns the greater of two natural numbers. Usually accessed via `Max.max`.
--|
--|   Returns `m` if `n ≤ m`, or `n` if `m ≤ n`.
--|
--|   Examples:
--|   * `max 0 5 = 5`
--|   * `max 4 5 = 5`
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
