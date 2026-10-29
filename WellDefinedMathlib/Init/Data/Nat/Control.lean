module

public import Init.Data.Nat.Control
import all Init.Data.Nat.Control
public import WellDefined
public import WellDefinedMathlib.Init.Data.Bool
public import WellDefinedMathlib.Init.Data.Int.DivMod.Basic
public import WellDefinedMathlib.Init.Data.Nat.Gcd

/-!
# Well-definedness tags for `Init.Data.Nat.Control`

Mirror of `Init.Data.Nat.Control` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Control`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.forM.{u_1} {m : Type → Type u_1} [Monad m] (n : Nat)
--|    (f : (i : Nat) → i < n → m Unit) : m Unit
--|   Executes a monadic action on all the numbers less than some bound, in increasing order.
--|
--|   Example:
--|   ````lean example
--|   #eval Nat.forM 5 fun i _ => IO.println i
--|   ````
--|   ````output
--|   …
-- skip: monadic loops

--| def Nat.forRevM.{u_1} {m : Type → Type u_1} [Monad m] (n : Nat)
--|    (f : (i : Nat) → i < n → m Unit) : m Unit
--|   Executes a monadic action on all the numbers less than some bound, in decreasing order.
--|
--|   Example:
--|   ````lean example
--|   #eval Nat.forRevM 5 fun i _ => IO.println i
--|   ````
--|   ````output
--|   …
-- skip: monadic loops

--| def Nat.foldM.{u, v} {α : Type u} {m : Type u → Type v} [Monad m] (n : Nat)
--|    (f : (i : Nat) → i < n → α → m α) (init : α) : m α
--|   Iterates the application of a monadic function `f` to a starting value `init`, `n` times. At
--|   each step, `f` is applied to the current value and to the next natural number less than `n`,
--|   in increasing order.
-- skip: monadic loops

--| def Nat.foldRevM.{u, v} {α : Type u} {m : Type u → Type v} [Monad m] (n : Nat)
--|    (f : (i : Nat) → i < n → α → m α) (init : α) : m α
--|   Iterates the application of a monadic function `f` to a starting value `init`, `n` times. At
--|   each step, `f` is applied to the current value and to the next natural number less than `n`,
--|   in decreasing order.
-- skip: monadic loops

--| def Nat.allM.{u_1} {m : Type → Type u_1} [Monad m] (n : Nat)
--|    (p : (i : Nat) → i < n → m Bool) : m Bool
--|   Checks whether the monadic predicate `p` returns `true` for all numbers less that the given
--|   bound. Numbers are checked in increasing order until `p` returns false, after which no further
--|   are checked.
-- skip: monadic loops

--| def Nat.anyM.{u_1} {m : Type → Type u_1} [Monad m] (n : Nat)
--|    (p : (i : Nat) → i < n → m Bool) : m Bool
--|   Checks whether there is some number less that the given bound for which the monadic predicate
--|   `p` returns `true`. Numbers are checked in increasing order until `p` returns true, after
--|   which no further are checked.
-- skip: monadic loops

/-! ## Tags of operations not declared in this module -/
