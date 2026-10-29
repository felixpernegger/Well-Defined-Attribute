module

public import Init.Data.Ord.Basic
import all Init.Data.Ord.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Ord.Basic`

Mirror of `Init.Data.Ord.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Ord.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def instReprOrdering.repr : Ordering → Nat → Std.Format
-- total

--| def Ordering.swap : Ordering → Ordering
--|   Swaps less-than and greater-than ordering results.
--|
--|   Examples:
--|   * `Ordering.lt.swap = Ordering.gt`
--|   * `Ordering.eq.swap = Ordering.eq`
--|   * `Ordering.gt.swap = Ordering.lt`
-- total

--| def Ordering.then (a b : Ordering) : Ordering
--|   If `a` and `b` are `Ordering`, then `a.then b` returns `a` unless it is `.eq`, in which case
--|   it returns `b`. Additionally, it has “short-circuiting” behavior similar to boolean `&&`: if
--|   `a` is not `.eq` then the expression for `b` is not evaluated.
--|
--|   This is a useful primitive for constructing lexicographic comparator functions. The `deriving
--|   Ord` syntax on a structure uses the `Ord` instance to compare each field in order, combining
--|   the results equivalently to `Ordering.then`.
--|   …
-- total

--| def Ordering.then' (a b : Ordering) : Ordering
--|   Version of `Ordering.then'` for proof by reflection.
-- total

--| def Ordering.isEq : Ordering → Bool
--|   Checks whether the ordering is `eq`.
-- total

--| def Ordering.isNe : Ordering → Bool
--|   Checks whether the ordering is not `eq`.
-- total

--| def Ordering.isLE : Ordering → Bool
--|   Checks whether the ordering is `lt` or `eq`.
-- total

--| def Ordering.isLT : Ordering → Bool
--|   Checks whether the ordering is `lt`.
-- total

--| def Ordering.isGT : Ordering → Bool
--|   Checks whether the ordering is `gt`.
-- total

--| def Ordering.isGE : Ordering → Bool
--|   Checks whether the ordering is `gt` or `eq`.
-- total

--| def compareOfLessAndEq.{u_1} {α : Type u_1} (x y : α) [LT α] [Decidable (x < y)]
--|    [DecidableEq α] : Ordering
--|   Uses decidable less-than and equality relations to find an `Ordering`.
--|
--|   In particular, if `x < y` then the result is `Ordering.lt`. If `x = y` then the result is
--|   `Ordering.eq`. Otherwise, it is `Ordering.gt`.
--|
--|   `compareOfLessAndBEq` uses `BEq` instead of `DecidableEq`.
-- total

--| def compareOfLessAndBEq.{u_1} {α : Type u_1} (x y : α) [LT α] [Decidable (x < y)]
--|    [BEq α] : Ordering
--|   Uses a decidable less-than relation and Boolean equality to find an `Ordering`.
--|
--|   In particular, if `x < y` then the result is `Ordering.lt`. If `x == y` then the result is
--|   `Ordering.eq`. Otherwise, it is `Ordering.gt`.
--|
--|   `compareOfLessAndEq` uses `DecidableEq` instead of `BEq`.
-- total

--| def compareLex.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (cmp₁ cmp₂ : α → β → Ordering)
--|    (a : α) (b : β) : Ordering
--|   Compares `a` and `b` lexicographically by `cmp₁` and `cmp₂`.
--|
--|   `a` and `b` are first compared by `cmp₁`. If this returns `Ordering.eq`, `a` and `b` are
--|   compared by `cmp₂` to break the tie.
--|
--|   To lexicographically combine two `Ordering`s, use `Ordering.then`.
-- total

--| def compareOn.{u_1, u_2} {β : Type u_1} {α : Sort u_2} [ord : Ord β] (f : α → β)
--|    (x y : α) : Ordering
--|   Compares two values by comparing the results of applying a function.
--|
--|   In particular, `x` is compared to `y` by comparing `f x` and `f y`.
--|
--|   Examples:
--|   * `compareOn (·.length) "apple" "banana" = .lt`
--|   * `compareOn (· % 3) 5 6 = .gt`
--|   * `compareOn (·.foldl max 0) [1, 2, 3] [3, 2, 1] = .eq`
-- total

--| instance instOrdNat : Ord Nat

--| instance instOrdInt : Ord Int

--| instance instOrdBool : Ord Bool

--| instance instOrdFin (n : Nat) : Ord (Fin n)

--| instance instOrdChar : Ord Char

--| instance instOrdBitVec {n : Nat} : Ord (BitVec n)

--| instance instOrdOption.{u_1} {α : Type u_1} [Ord α] : Ord (Option α)

--| instance instOrdOrdering : Ord Ordering

--| def List.compareLex.{u_1} {α : Type u_1} (cmp : α → α → Ordering) :
--|    List α → List α → Ordering
-- total

--| instance List.instOrd.{u_1} {α : Type u_1} [Ord α] : Ord (List α)

--| def lexOrd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Ord α] [Ord β] : Ord (α × β)
--|   The lexicographic order on pairs.
-- total

--| def beqOfOrd.{u_1} {α : Type u_1} [Ord α] : BEq α
--|   Constructs an `BEq` instance from an `Ord` instance that asserts that the result of `compare`
--|   is `Ordering.eq`.
-- total

--| def ltOfOrd.{u_1} {α : Type u_1} [Ord α] : LT α
--|   Constructs an `LT` instance from an `Ord` instance that asserts that the result of `compare`
--|   is `Ordering.lt`.
-- total

--| def leOfOrd.{u_1} {α : Type u_1} [Ord α] : LE α
--|   Constructs an `LE` instance from an `Ord` instance that asserts that the result of `compare`
--|   satisfies `Ordering.isLE`.
-- total

--| abbrev Ord.toBEq.{u_1} {α : Type u_1} (ord : Ord α) : BEq α
--|   Constructs a `BEq` instance from an `Ord` instance.
-- total

--| abbrev Ord.toLT.{u_1} {α : Type u_1} (ord : Ord α) : LT α
--|   Constructs an `LT` instance from an `Ord` instance.
-- total

--| abbrev Ord.toLE.{u_1} {α : Type u_1} (ord : Ord α) : LE α
--|   Constructs an `LE` instance from an `Ord` instance.
-- total

--| def Ord.opposite.{u_1} {α : Type u_1} (ord : Ord α) : Ord α
--|   Inverts the order of an `Ord` instance.
--|
--|   The result is an `Ord α` instance that returns `Ordering.lt` when `ord` would return
--|   `Ordering.gt` and that returns `Ordering.gt` when `ord` would return `Ordering.lt`.
-- total

--| def Ord.on.{u_1, u_2} {β : Type u_1} {α : Type u_2} : Ord β → (f : α → β) → Ord α
--|   Constructs an `Ord` instance that compares values according to the results of `f`.
--|
--|   In particular, `ord.on f` compares `x` and `y` by comparing `f x` and `f y` according to
--|   `ord`.
--|
--|   The function `compareOn` can be used to perform this comparison without constructing an
--|   intermediate `Ord` instance.
-- total

--| abbrev Ord.lex.{u_1, u_2} {α : Type u_1} {β : Type u_2} : Ord α → Ord β → Ord (α × β)
--|   Constructs the lexicographic order on products `α × β` from orders for `α` and `β`.
-- total

--| def Ord.lex'.{u_1} {α : Type u_1} (ord₁ ord₂ : Ord α) : Ord α
--|   Constructs an `Ord` instance from two existing instances by combining them lexicographically.
--|
--|   The resulting instance compares elements first by `ord₁` and then, if this returns
--|   `Ordering.eq`, by `ord₂`.
--|
--|   The function `compareLex` can be used to perform this comparison without constructing an
--|   intermediate `Ord` instance. `Ordering.then` can be used to lexicographically combine the
--|   results of comparisons.
-- total

/-! ## Tags of operations not declared in this module -/
