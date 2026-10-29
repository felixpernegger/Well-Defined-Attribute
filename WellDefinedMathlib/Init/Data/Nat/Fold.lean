module

public import Init.Data.Nat.Fold
import all Init.Data.Nat.Fold
public import WellDefined
public import WellDefinedMathlib.Init.Data.List.FinRange

/-!
# Well-definedness tags for `Init.Data.Nat.Fold`

Mirror of `Init.Data.Nat.Fold` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Nat.Fold`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.fold.{u} {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (init : α) : α
--|   Iterates the application of a function `f` to a starting value `init`, `n` times. At each
--|   step, `f` is applied to the current value and to the next natural number less than `n`, in
--|   increasing order.
--|
--|   Examples:
--|   * `Nat.fold 3 f init = (init |> f 0 (by simp) |> f 1 (by simp) |> f 2 (by simp))`
--|   * `Nat.fold 4 (fun i _ xs => xs.push i) #[] = #[0, 1, 2, 3]`
--|   * `Nat.fold 0 (fun i _ xs => xs.push i) #[] = #[]`
-- total

--| def Nat.foldTR.{u} {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (init : α) : α
--|   Iterates the application of a function `f` to a starting value `init`, `n` times. At each
--|   step, `f` is applied to the current value and to the next natural number less than `n`, in
--|   increasing order.
--|
--|   This is a tail-recursive version of `Nat.fold` that's used at runtime.
--|
--|   Examples:
--|   …
-- total

--| def Nat.foldRev.{u} {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (init : α) : α
--|   Iterates the application of a function `f` to a starting value `init`, `n` times. At each
--|   step, `f` is applied to the current value and to the next natural number less than `n`, in
--|   decreasing order.
--|
--|   Examples:
--|   * `Nat.foldRev 3 f init = (f 0 (by simp) <| f 1 (by simp) <| f 2 (by simp) init)`
--|   * `Nat.foldRev 4 (fun i _ xs => xs.push i) #[] = #[3, 2, 1, 0]`
--|   * `Nat.foldRev 0 (fun i _ xs => xs.push i) #[] = #[]`
-- total

--| def Nat.any (n : Nat) (f : (i : Nat) → i < n → Bool) : Bool
--|   Checks whether there is some number less that the given bound for which `f` returns `true`.
--|
--|   Examples:
--|   * `Nat.any 4 (fun i _ => i < 5) = true`
--|   * `Nat.any 7 (fun i _ => i < 5) = true`
--|   * `Nat.any 7 (fun i _ => i % 2 = 0) = true`
--|   * `Nat.any 1 (fun i _ => i % 2 = 1) = false`
-- total

--| def Nat.anyTR (n : Nat) (f : (i : Nat) → i < n → Bool) : Bool
--|   Checks whether there is some number less that the given bound for which `f` returns `true`.
--|
--|   This is a tail-recursive equivalent of `Nat.any` that's used at runtime.
--|
--|   Examples:
--|   * `Nat.anyTR 4 (fun i _ => i < 5) = true`
--|   * `Nat.anyTR 7 (fun i _ => i < 5) = true`
--|   …
-- total

--| def Nat.all (n : Nat) (f : (i : Nat) → i < n → Bool) : Bool
--|   Checks whether `f` returns `true` for every number strictly less than a bound.
--|
--|   Examples:
--|   * `Nat.all 4 (fun i _ => i < 5) = true`
--|   * `Nat.all 7 (fun i _ => i < 5) = false`
--|   * `Nat.all 7 (fun i _ => i % 2 = 0) = false`
--|   * `Nat.all 1 (fun i _ => i % 2 = 0) = true`
-- total

--| def Nat.allTR (n : Nat) (f : (i : Nat) → i < n → Bool) : Bool
--|   Checks whether `f` returns `true` for every number strictly less than a bound.
--|
--|   This is a tail-recursive equivalent of `Nat.all` that's used at runtime.
--|
--|   Examples:
--|   * `Nat.allTR 4 (fun i _ => i < 5) = true`
--|   * `Nat.allTR 7 (fun i _ => i < 5) = false`
--|   …
-- total

--| def Nat.dfold.{u} (n : Nat) {α : (i : Nat) → autoParam (i ≤ n) Nat.dfold._auto_1 → Type u}
--|    (f : (i : Nat) → (h : i < n) → α i ⋯ → α (i + 1) ⋯) (init : α 0 ⋯) : α n ⋯
--|   `Nat.dfold` evaluates `f` on the numbers up to `n` exclusive, in increasing order:
--|   * `Nat.dfold f 3 init = init |> f 0 |> f 1 |> f 2` The input and output types of `f` are
--|   indexed by the current index, i.e. `f : (i : Nat) → (h : i < n) → α i → α (i + 1)`.
-- total

--| def Nat.dfoldRev.{u} (n : Nat)
--|    {α : (i : Nat) → autoParam (i ≤ n) Nat.dfoldRev._auto_1 → Type u}
--|    (f : (i : Nat) → (h : i < n) → α (i + 1) ⋯ → α i ⋯) (init : α n ⋯) : α 0 ⋯
--|   `Nat.dfoldRev` evaluates `f` on the numbers up to `n` exclusive, in decreasing order:
--|   * `Nat.dfoldRev f 3 init = f 0 <| f 1 <| f 2 <| init` The input and output types of `f` are
--|   indexed by the current index, i.e. `f : (i : Nat) → (h : i < n) → α (i + 1) → α i`.
-- total

--| def Prod.foldI.{u} {α : Type u} (i : Nat × Nat)
--|    (f : (j : Nat) → i.fst ≤ j → j < i.snd → α → α) (init : α) : α
--|   Combines an initial value with each natural number from a range, in increasing order.
--|
--|   In particular, `(start, stop).foldI f init` applies `f`on all the numbers from `start`
--|   (inclusive) to `stop` (exclusive) in increasing order:
--|
--|   Examples:
--|   * `(5, 8).foldI (fun j _ _ xs => xs.push j) #[] = (#[] |>.push 5 |>.push 6 |>.push 7)`
--|   …
-- total

--| def Prod.anyI (i : Nat × Nat) (f : (j : Nat) → i.fst ≤ j → j < i.snd → Bool) : Bool
--|   Checks whether a predicate holds for any natural number in a range.
--|
--|   In particular, `(start, stop).allI f` returns true if `f` is true for any natural number from
--|   `start` (inclusive) to `stop` (exclusive).
--|
--|   Examples:
--|   * `(5, 8).anyI (fun j _ _ => j == 6) = (5 == 6) || (6 == 6) || (7 == 6)`
--|   …
-- total

--| def Prod.allI (i : Nat × Nat) (f : (j : Nat) → i.fst ≤ j → j < i.snd → Bool) : Bool
--|   Checks whether a predicate holds for all natural numbers in a range.
--|
--|   In particular, `(start, stop).allI f` returns true if `f` is true for all natural numbers from
--|   `start` (inclusive) to `stop` (exclusive).
--|
--|   Examples:
--|   * `(5, 8).allI (fun j _ _ => j < 10) = (5 < 10) && (6 < 10) && (7 < 10)`
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
