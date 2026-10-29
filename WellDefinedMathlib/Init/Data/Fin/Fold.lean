module

public import Init.Data.Fin.Fold
import all Init.Data.Fin.Fold
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Lemmas

/-!
# Well-definedness tags for `Init.Data.Fin.Fold`

Mirror of `Init.Data.Fin.Fold` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Fin.Fold`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Fin.foldl.{u_1} {α : Sort u_1} (n : Nat) : (α → Fin n → α) → α → α
--|   Combine all the values that can be represented by `Fin n` with an initial value, starting at
--|   `0` and nesting to the left.
--|
--|   Example:
--|   * `Fin.foldl 3 (· + ·.val) (0 : Nat) = ((0 + (0 : Fin 3).val) + (1 : Fin 3).val) + (2 : Fin
--|   3).val`
-- total

--| def Fin.foldl.loop.{u_1} {α : Sort u_1} (n : Nat) (f : α → Fin n → α) (x : α) (i : Nat) :
--|    α
--|   Inner loop for `Fin.foldl`. `Fin.foldl.loop n f x i = f (f (f x i) ...) (n-1)`.
-- total

--| def Fin.foldlTR.{u_1} {α : Sort u_1} (n : Nat) (f : α → Fin n → α) (init : α) : α
--|   Tail-recursive implementation of `Fin.foldl`, used by the compiler.
-- total

--| def Fin.foldr.{u_1} {α : Sort u_1} (n : Nat) (f : Fin n → α → α) (init : α) : α
--|   Combine all the values that can be represented by `Fin n` with an initial value, starting at
--|   `n - 1` and nesting to the right.
--|
--|   Example:
--|   * `Fin.foldr 3 (·.val + ·) (0 : Nat) = (0 : Fin 3).val + ((1 : Fin 3).val + ((2 : Fin 3).val +
--|   0))`
-- total

--| def Fin.foldr.loop.{u_1} {α : Sort u_1} (n : Nat) (f : Fin n → α → α) (i : Nat) :
--|    i ≤ n → α → α
--|   Inner loop for `Fin.foldr`. `Fin.foldr.loop n f i x = f 0 (f ... (f (i-1) x))`
-- total

--| def Fin.foldlM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Monad m] (n : Nat)
--|    (f : α → Fin n → m α) (init : α) : m α
--|   Folds a monadic function over all the values in `Fin n` from left to right, starting with `0`.
--|
--|   It is the sequence of steps:
--|   ```
--|   Fin.foldlM n f x₀ = do
--|     let x₁ ← f x₀ 0
--|     let x₂ ← f x₁ 1
--|   …
-- total

--| def Fin.foldrM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Monad m] (n : Nat)
--|    (f : Fin n → α → m α) (init : α) : m α
--|   Folds a monadic function over `Fin n` from right to left, starting with `n-1`.
--|
--|   It is the sequence of steps:
--|   ```
--|   Fin.foldrM n f xₙ = do
--|     let xₙ₋₁ ← f (n-1) xₙ
--|     let xₙ₋₂ ← f (n-2) xₙ₋₁
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
