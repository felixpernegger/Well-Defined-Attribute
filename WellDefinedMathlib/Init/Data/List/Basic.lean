module

public import Init.Data.List.Basic
import all Init.Data.List.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Nat.Basic

/-!
# Well-definedness tags for `Init.Data.List.Basic`

Mirror of `Init.Data.List.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance List.instBEq.{u} {α : Type u} [BEq α] : BEq (List α)

--| def List.isEqv.{u} {α : Type u} (as bs : List α) (eqv : α → α → Bool) : Bool
--|   Returns `true` if `as` and `bs` have the same length and they are pairwise related by `eqv`.
--|
--|   `O(min |as| |bs|)`. Short-circuits at the first non-related pair of elements.
--|
--|   Examples:
--|   * `[1, 2, 3].isEqv [2, 3, 4] (· < ·) = true`
--|   * `[1, 2, 3].isEqv [2, 2, 4] (· < ·) = false`
--|   * `[1, 2, 3].isEqv [2, 3] (· < ·) = false`
-- total

--| abbrev List.lt.{u} {α : Type u} [LT α] : List α → List α → Prop
--|   Lexicographic ordering of lists with respect to an ordering on their elements.
--|
--|   `as < bs` if
--|   * `as` is empty and `bs` is non-empty, or
--|   * both `as` and `bs` are non-empty, and the head of `as` is less than the head of `bs`, or
--|   * both `as` and `bs` are non-empty, their heads are equal, and the tail of `as` is less than
--|   the tail of `bs`.
-- total

--| instance List.instLT.{u} {α : Type u} [LT α] : LT (List α)

--| def List.le.{u} {α : Type u} [LT α] (as bs : List α) : Prop
--|   Non-strict ordering of lists with respect to a strict ordering of their elements.
--|
--|   `as ≤ bs` if `¬ bs < as`.
--|
--|   This relation can be treated as a lexicographic order if the underlying `LT α` instance is
--|   well-behaved. In particular, it should be irreflexive, asymmetric, and antisymmetric. These
--|   requirements are precisely formulated in `List.cons_le_cons_iff`. If these hold, then `as ≤
--|   …
-- total

--| instance List.instLE.{u} {α : Type u} [LT α] : LE (List α)

--| def List.lex.{u} {α : Type u} [BEq α] (l₁ l₂ : List α)
--|    (lt : α → α → Bool := by exact (· < ·)) : Bool
--|   Compares lists lexicographically with respect to a comparison on their elements.
--|
--|   The lexicographic order with respect to `lt` is:
--|   * `[].lex (b :: bs)` is `true`
--|   * `as.lex []` is `false`
--|   * `(a :: as).lex (b :: bs)` is true if `lt a b` or `a == b` and `lex lt as bs` is true.
-- total

--| def List.getLast.{u} {α : Type u} (as : List α) : as ≠ [] → α
--|   Returns the last element of a non-empty list.
--|
--|   Examples:
--|   * `["circle", "rectangle"].getLast (by decide) = "rectangle"`
--|   * `["circle"].getLast (by decide) = "circle"`
-- total

--| def List.getLast?.{u} {α : Type u} : List α → Option α
--|   Returns the last element in the list, or `none` if the list is empty.
--|
--|   Alternatives include `List.getLastD`, which takes a fallback value for empty lists, and
--|   `List.getLast!`, which panics on empty lists.
--|
--|   Examples:
--|   * `["circle", "rectangle"].getLast? = some "rectangle"`
--|   …
-- total

--| def List.getLastD.{u} {α : Type u} (as : List α) (fallback : α) : α
--|   Returns the last element in the list, or `fallback` if the list is empty.
--|
--|   Alternatives include `List.getLast?`, which returns an `Option`, and `List.getLast!`, which
--|   panics on empty lists.
--|
--|   Examples:
--|   * `["circle", "rectangle"].getLastD "oval" = "rectangle"`
--|   …
-- total

--| def List.head.{u} {α : Type u} (as : List α) : as ≠ [] → α
--|   Returns the first element of a non-empty list.
-- total

--| def List.head?.{u} {α : Type u} : List α → Option α
--|   Returns the first element in the list, if there is one. Returns `none` if the list is empty.
--|
--|   Use `List.headD` to provide a fallback value for empty lists, or `List.head!` to panic on
--|   empty lists.
--|
--|   Examples:
--|   * `([] : List Nat).head? = none`
--|   * `[3, 2, 1].head? = some 3`
-- total

--| def List.headD.{u} {α : Type u} (as : List α) (fallback : α) : α
--|   Returns the first element in the list if there is one, or `fallback` if the list is empty.
--|
--|   Use `List.head?` to return an `Option`, and `List.head!` to panic on empty lists.
--|
--|   Examples:
--|   * `[].headD "empty" = "empty"`
--|   * `[].headD 2 = 2`
--|   * `["head", "shoulders", "knees"].headD "toes" = "head"`
-- total

--| def List.tail.{u} {α : Type u} : List α → List α
--|   Drops the first element of a nonempty list, returning the tail. Returns `[]` when the argument
--|   is empty.
--|
--|   Examples:
--|   * `["apple", "banana", "grape"].tail = ["banana", "grape"]`
--|   * `["apple"].tail = []`
--|   * `([] : List String).tail = []`
-- Questionable: on `[]` this documentedly returns `[]`.
declare_well_defined {α : Type _} (l : List α) : l.tail if l ≠ []

--| def List.tail?.{u} {α : Type u} : List α → Option (List α)
--|   Drops the first element of a nonempty list, returning the tail. Returns `none` when the
--|   argument is empty.
--|
--|   Alternatives include `List.tail`, which returns the empty list on failure, `List.tailD`, which
--|   returns an explicit fallback value, and `List.tail!`, which panics on the empty list.
--|
--|   Examples:
--|   …
-- total

--| def List.tailD.{u} {α : Type u} (l fallback : List α) : List α
--|   Drops the first element of a nonempty list, returning the tail. Returns `none` when the
--|   argument is empty.
--|
--|   Alternatives include `List.tail`, which returns the empty list on failure, `List.tail?`, which
--|   returns an `Option`, and `List.tail!`, which panics on the empty list.
--|
--|   Examples:
--|   …
-- total

--| def List.filter.{u} {α : Type u} (p : α → Bool) (l : List α) : List α
--|   Returns the list of elements in `l` for which `p` returns `true`.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[1, 2, 5, 2, 7, 7].filter (· > 2) = [5, 7, 7]`
--|   * `[1, 2, 5, 2, 7, 7].filter (fun _ => false) = []`
--|   * `[1, 2, 5, 2, 7, 7].filter (fun _ => true) = [1, 2, 5, 2, 7, 7]`
-- total

--| def List.filterMap.{u, v} {α : Type u} {β : Type v} (f : α → Option β) : List α → List β
--|   Applies a function that returns an `Option` to each element of a list, collecting the
--|   non-`none` values.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   ```lean example
--|   …
-- total

--| def List.foldr.{u, v} {α : Type u} {β : Type v} (f : α → β → β) (init : β) (l : List α) :
--|    β
--|   Folds a function over a list from the right, accumulating a value starting with `init`. The
--|   accumulated value is combined with each element of the list in reverse order, using `f`.
--|
--|   `O(|l|)`. Replaced at runtime with `List.foldrTR`.
--|
--|   Examples:
--|   * `[a, b, c].foldr f init  = f a (f b (f c init))`
--|   …
-- total

--| def List.reverseAux.{u} {α : Type u} : List α → List α → List α
--|   Auxiliary for `List.reverse`. `List.reverseAux l r = l.reverse ++ r`, but it is defined
--|   directly.
-- total

--| def List.reverse.{u} {α : Type u} (as : List α) : List α
--|   Reverses a list.
--|
--|   `O(|as|)`.
--|
--|   Because of the “functional but in place” optimization implemented by Lean's compiler, this
--|   function does not allocate a new list when its reference to the input list is unshared: it
--|   simply walks the linked list and reverses all the node pointers.
--|   …
-- total

--| def List.appendTR.{u} {α : Type u} (as bs : List α) : List α
--|   Appends two lists. Normally used via the `++` operator.
--|
--|   Appending lists takes time proportional to the length of the first list: `O(|xs|)`.
--|
--|   This is a tail-recursive version of `List.append`.
--|
--|   Examples:
--|   …
-- skip: runtime implementation

--| instance List.instAppend.{u} {α : Type u} : Append (List α)

--| def List.singleton.{u} {α : Type u} (a : α) : List α
--|   Constructs a single-element list.
--|
--|   Examples:
--|   * `List.singleton 5 = [5]`.
--|   * `List.singleton "green" = ["green"]`.
--|   * `List.singleton [1, 2, 3] = [[1, 2, 3]]`
-- total

--| def List.replicate.{u} {α : Type u} (n : Nat) (a : α) : List α
--|   Creates a list that contains `n` copies of `a`.
--|
--|   * `List.replicate 5 "five" = ["five", "five", "five", "five", "five"]`
--|   * `List.replicate 0 "zero" = []`
--|   * `List.replicate 2 ' ' = [' ', ' ']`
-- total

--| def List.leftpad.{u} {α : Type u} (n : Nat) (a : α) (l : List α) : List α
--|   Pads `l : List α` on the left with repeated occurrences of `a : α` until it is of length `n`.
--|   If `l` already has at least `n` elements, it is returned unmodified.
--|
--|   Examples:
--|   * `[1, 2, 3].leftpad 5 0 = [0, 0, 1, 2, 3]`
--|   * `["red", "green", "blue"].leftpad 4 "blank" = ["blank", "red", "green", "blue"]`
--|   * `["red", "green", "blue"].leftpad 3 "blank" = ["red", "green", "blue"]`
--|   * `["red", "green", "blue"].leftpad 1 "blank" = ["red", "green", "blue"]`
-- total

--| def List.rightpad.{u} {α : Type u} (n : Nat) (a : α) (l : List α) : List α
--|   Pads `l : List α` on the right with repeated occurrences of `a : α` until it is of length `n`.
--|   If `l` already has at least `n` elements, it is returned unmodified.
--|
--|   Examples:
--|   * `[1, 2, 3].rightpad 5 0 = [1, 2, 3, 0, 0]`
--|   * `["red", "green", "blue"].rightpad 4 "blank" = ["red", "green", "blue", "blank"]`
--|   * `["red", "green", "blue"].rightpad 3 "blank" = ["red", "green", "blue"]`
--|   * `["red", "green", "blue"].rightpad 1 "blank" = ["red", "green", "blue"]`
-- total

--| instance List.instEmptyCollection.{u} {α : Type u} : EmptyCollection (List α)

--| def List.isEmpty.{u} {α : Type u} : List α → Bool
--|   Checks whether a list is empty.
--|
--|   `O(1)`.
--|
--|   Examples:
--|   * `[].isEmpty = true`
--|   * `["grape"].isEmpty = false`
--|   * `["apple", "banana"].isEmpty = false`
-- total

--| def List.elem.{u} {α : Type u} [BEq α] (a : α) (l : List α) : Bool
--|   Checks whether `a` is an element of `l`, using `==` to compare elements.
--|
--|   `O(|l|)`. `List.contains` is a synonym that takes the list before the element.
--|
--|   The preferred simp normal form is `l.contains a`. When `LawfulBEq α` is available, `l.contains
--|   a = true ↔ a ∈ l` and `l.contains a = false ↔ a ∉ l`.
--|
--|   …
-- total

--| abbrev List.contains.{u} {α : Type u} [BEq α] (as : List α) (a : α) : Bool
--|   Checks whether `a` is an element of `as`, using `==` to compare elements.
--|
--|   `O(|as|)`. `List.elem` is a synonym that takes the element before the list.
--|
--|   The preferred simp normal form is `l.contains a`, and when `LawfulBEq α` is available,
--|   `l.contains a = true ↔ a ∈ l` and `l.contains a = false ↔ a ∉ l`.
--|
--|   …
-- total

--| instance List.instMembership.{u} {α : Type u} : Membership α (List α)

--| def List.take.{u} {α : Type u} (n : Nat) (xs : List α) : List α
--|   Extracts the first `n` elements of `xs`, or the whole list if `n` is greater than `xs.length`.
--|
--|   `O(min n |xs|)`.
--|
--|   Examples:
--|   * `[a, b, c, d, e].take 0 = []`
--|   * `[a, b, c, d, e].take 3 = [a, b, c]`
--|   * `[a, b, c, d, e].take 6 = [a, b, c, d, e]`
-- total

--| def List.drop.{u} {α : Type u} (n : Nat) (xs : List α) : List α
--|   Removes the first `n` elements of the list `xs`. Returns the empty list if `n` is greater than
--|   the length of the list.
--|
--|   `O(min n |xs|)`.
--|
--|   Examples:
--|   * `[0, 1, 2, 3, 4].drop 0 = [0, 1, 2, 3, 4]`
--|   …
-- total

--| abbrev List.extract.{u} {α : Type u} (l : List α) (start : Nat := 0)
--|    (stop : Nat := l.length) : List α
--|   Returns the slice of `l` from indices `start` (inclusive) to `stop` (exclusive).
--|
--|   Examples:
--|   * [0, 1, 2, 3, 4, 5].extract 1 2 = [1]
--|   * [0, 1, 2, 3, 4, 5].extract 2 2 = []
--|   * [0, 1, 2, 3, 4, 5].extract 2 4 = [2, 3]
--|   * [0, 1, 2, 3, 4, 5].extract 2 = [2, 3, 4, 5]
--|   * [0, 1, 2, 3, 4, 5].extract (stop := 2) = [0, 1]
-- Questionable: like `Array.extract`, `stop` is clamped and `start ≥ stop` gives `[]`.
declare_well_defined {α : Type _} (l : List α) (start stop : Nat) :
    l.extract start stop if [start ≤ stop, stop ≤ l.length]

--| def List.takeWhile.{u} {α : Type u} (p : α → Bool) (xs : List α) : List α
--|   Returns the longest initial segment of `xs` for which `p` returns true.
--|
--|   `O(|xs|)`.
--|
--|   Examples:
--|   * `[7, 6, 4, 8].takeWhile (· > 5) = [7, 6]`
--|   * `[7, 6, 6, 5].takeWhile (· > 5) = [7, 6, 6]`
--|   * `[7, 6, 6, 8].takeWhile (· > 5) = [7, 6, 6, 8]`
-- total

--| def List.dropWhile.{u} {α : Type u} (p : α → Bool) : List α → List α
--|   Removes the longest prefix of a list for which `p` returns `true`.
--|
--|   Elements are removed from the list until one is encountered for which `p` returns `false`.
--|   This element and the remainder of the list are returned.
--|
--|   `O(|l|)`.
--|
--|   …
-- total

--| def List.partition.{u} {α : Type u} (p : α → Bool) (as : List α) : List α × List α
--|   Returns a pair of lists that together contain all the elements of `as`. The first list
--|   contains those elements for which `p` returns `true`, and the second contains those for which
--|   `p` returns `false`.
--|
--|   `O(|l|)`. `as.partition p` is equivalent to `(as.filter p, as.filter (not ∘ p))`, but it is
--|   slightly more efficient since it only has to do one pass over the list.
--|
--|   …
-- total

--| def List.partition.loop.{u} {α : Type u} (p : α → Bool) :
--|    List α → List α × List α → List α × List α
-- total

--| def List.dropLast.{u_1} {α : Type u_1} : List α → List α
--|   Removes the last element of the list, if one exists.
--|
--|   Examples:
--|   * `[].dropLast = []`
--|   * `["tea"].dropLast = []`
--|   * `["tea", "coffee", "juice"].dropLast = ["tea", "coffee"]`
-- Questionable: on `[]` this documentedly returns `[]`.
-- trusted: false obligation, overlapping `match` arms of `dropLast` give `as ≠ []` in the arm `a ::
-- as` (also reached for `[a]`)
declare_well_defined trusted {α : Type _} (l : List α) : l.dropLast if l ≠ []

--| def List.Subset.{u} {α : Type u} (l₁ l₂ : List α) : Prop
--|   `l₁ ⊆ l₂` means that every element of `l₁` is also an element of `l₂`, ignoring multiplicity.
-- total

--| instance List.instHasSubset.{u} {α : Type u} : HasSubset (List α)

--| def List.isSublist.{u} {α : Type u} [BEq α] : List α → List α → Bool
--|   True if the first list is a potentially non-contiguous sub-sequence of the second list,
--|   comparing elements with the `==` operator.
--|
--|   The relation `List.Sublist` is a logical characterization of this property.
--|
--|   Examples:
--|   * `[1, 3].isSublist [0, 1, 2, 3, 4] = true`
--|   * `[1, 3].isSublist [0, 1, 2, 4] = false`
-- total

--| def List.IsPrefix.{u} {α : Type u} (l₁ l₂ : List α) : Prop
--|   The first list is a prefix of the second.
--|
--|   `IsPrefix l₁ l₂`, written `l₁ <+: l₂`, means that there exists some `t : List α` such that
--|   `l₂` has the form `l₁ ++ t`.
--|
--|   The function `List.isPrefixOf` is a Boolean equivalent.
--|
--|   …
-- total

--| def List.isPrefixOf.{u} {α : Type u} [BEq α] : List α → List α → Bool
--|   Checks whether the first list is a prefix of the second.
--|
--|   The relation `List.IsPrefixOf` expresses this property with respect to logical equality.
--|
--|   Examples:
--|   * `[1, 2].isPrefixOf [1, 2, 3] = true`
--|   * `[1, 2].isPrefixOf [1, 2] = true`
--|   …
-- total

--| def List.isPrefixOf?.{u} {α : Type u} [BEq α] (l₁ l₂ : List α) : Option (List α)
--|   If the first list is a prefix of the second, returns the result of dropping the prefix.
--|
--|   In other words, `isPrefixOf? l₁ l₂` returns `some t` when `l₂ == l₁ ++ t`.
--|
--|   Examples:
--|   * `[1, 2].isPrefixOf? [1, 2, 3] = some [3]`
--|   * `[1, 2].isPrefixOf? [1, 2] = some []`
--|   …
-- total

--| def List.isSuffixOf.{u} {α : Type u} [BEq α] (l₁ l₂ : List α) : Bool
--|   Checks whether the first list is a suffix of the second.
--|
--|   The relation `List.IsSuffixOf` expresses this property with respect to logical equality.
--|
--|   Examples:
--|   * `[2, 3].isSuffixOf [1, 2, 3] = true`
--|   * `[2, 3].isSuffixOf [1, 2, 3, 4] = false`
--|   …
-- total

--| def List.isSuffixOf?.{u} {α : Type u} [BEq α] (l₁ l₂ : List α) : Option (List α)
--|   If the first list is a suffix of the second, returns the result of dropping the suffix from
--|   the second.
--|
--|   In other words, `isSuffixOf? l₁ l₂` returns `some t` when `l₂ == t ++ l₁`.
--|
--|   Examples:
--|   * `[2, 3].isSuffixOf? [1, 2, 3] = some [1]`
--|   …
-- total

--| def List.IsSuffix.{u} {α : Type u} (l₁ l₂ : List α) : Prop
--|   The first list is a suffix of the second.
--|
--|   `IsSuffix l₁ l₂`, written `l₁ <:+ l₂`, means that there exists some `t : List α` such that
--|   `l₂` has the form `t ++ l₁`.
--|
--|   The function `List.isSuffixOf` is a Boolean equivalent.
--|
--|   …
-- total

--| def List.IsInfix.{u} {α : Type u} (l₁ l₂ : List α) : Prop
--|   The first list is a contiguous sub-list of the second list. Typically written with the `<:+:`
--|   operator.
--|
--|   In other words, `l₁ <:+: l₂` means that there exist lists `s : List α` and `t : List α` such
--|   that `l₂` has the form `s ++ l₁ ++ t`.
--|
--|
--|   …
-- total

--| def List.isInfixOf_internal.{u} {α : Type u} [BEq α] (l₁ l₂ : List α) : Bool
--|   Checks whether the first list is a contiguous sub-list of the second.
--|
--|   The relation `List.IsInfixOf` expresses this property with respect to logical equality.
--|
--|   Examples:
--|   * `[2, 3].isInfixOf_internal [1, 2, 3, 4] = true`
--|   * `[2, 3].isInfixOf_internal [1, 3, 2, 4] = false`
--|   …
-- total

--| def List.splitAt.{u} {α : Type u} (n : Nat) (l : List α) : List α × List α
--|   Splits a list at an index, resulting in the first `n` elements of `l` paired with the
--|   remaining elements.
--|
--|   If `n` is greater than the length of `l`, then the resulting pair consists of `l` and the
--|   empty list. `List.splitAt` is equivalent to a combination of `List.take` and `List.drop`, but
--|   it is more efficient.
--|
--|   …
-- total

--| def List.splitAt.go.{u} {α : Type u} (l : List α) :
--|    List α → Nat → List α → List α × List α
--|   Auxiliary for `splitAt`: `splitAt.go l xs n acc = (acc.reverse ++ take n xs, drop n xs)` if `n
--|   < xs.length`, and `(l, [])` otherwise.
-- total

--| def List.rotateLeft.{u} {α : Type u} (xs : List α) (i : Nat := 1) : List α
--|   Rotates the elements of `xs` to the left, moving `i % xs.length` elements from the start of
--|   the list to the end.
--|
--|   `O(|xs|)`.
--|
--|   Examples:
--|   * `[1, 2, 3, 4, 5].rotateLeft 3 = [4, 5, 1, 2, 3]`
--|   …
-- total

--| def List.rotateRight.{u} {α : Type u} (xs : List α) (i : Nat := 1) : List α
--|   Rotates the elements of `xs` to the right, moving `i % xs.length` elements from the end of the
--|   list to the start.
--|
--|   After rotation, the element at `xs[n]` is at index `(i + n) % l.length`. `O(|xs|)`.
--|
--|   Examples:
--|   * `[1, 2, 3, 4, 5].rotateRight 3 = [3, 4, 5, 1, 2]`
--|   …
-- total

--| def List.Nodup.{u} {α : Type u} : List α → Prop
--|   The list has no duplicates: it contains every element at most once.
--|
--|   It is defined as `Pairwise (· ≠ ·)`: each element is unequal to all other elements.
-- total

--| def List.replace.{u} {α : Type u} [BEq α] (l : List α) (a b : α) : List α
--|   Replaces the first element of the list `l` that is equal to `a` with `b`. If no element is
--|   equal to `a`, then the list is returned unchanged.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[1, 4, 2, 3, 3, 7].replace 3 6 = [1, 4, 2, 6, 3, 7]`
--|   * `[1, 4, 2, 3, 3, 7].replace 5 6 = [1, 4, 2, 3, 3, 7]`
-- total

--| def List.modifyTailIdx.{u} {α : Type u} (l : List α) (i : Nat) (f : List α → List α) :
--|    List α
--|   Replaces the `n`th tail of `l` with the result of applying `f` to it. Returns the input
--|   without using `f` if the index is larger than the length of the List.
--|
--|   Examples:
--|   ```lean example
--|   ["circle", "square", "triangle"].modifyTailIdx 1 List.reverse
--|   ```
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
declare_well_defined {α : Type _} (l : List α) (i : Nat) (f : List α → List α) :
    l.modifyTailIdx i f if i ≤ l.length

--| def List.modifyTailIdx.go.{u} {α : Type u} (f : List α → List α) : Nat → List α → List α
-- total

--| def List.modifyHead.{u} {α : Type u} (f : α → α) : List α → List α
--|   Replace the head of the list with the result of applying `f` to it. Returns the empty list if
--|   the list is empty.
--|
--|   Examples:
--|   * `[1, 2, 3].modifyHead (· * 10) = [10, 2, 3]`
--|   * `[].modifyHead (· * 10) = []`
-- Questionable: on `[]` this documentedly returns `[]`.
declare_well_defined {α : Type _} (f : α → α) (l : List α) : l.modifyHead f if l ≠ []

--| def List.modify.{u} {α : Type u} (l : List α) (i : Nat) (f : α → α) : List α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|   If the index is invalid, the list is returned unmodified.
--|
--|   Examples:
--|   * `[1, 2, 3].modify 0 (· * 10) = [10, 2, 3]`
--|   * `[1, 2, 3].modify 2 (· * 10) = [1, 2, 30]`
--|   * `[1, 2, 3].modify 3 (· * 10) = [1, 2, 3]`
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
-- trusted: false obligation, overlapping `match` arms of `modify` give a goal `l ≠ []` that no
-- condition implies
declare_well_defined trusted {α : Type _} (l : List α) (i : Nat) (f : α → α) :
    l.modify i f if i < l.length

--| def List.insert.{u} {α : Type u} [BEq α] (a : α) (l : List α) : List α
--|   Inserts an element into a list without duplication.
--|
--|   If the element is present in the list, the list is returned unmodified. Otherwise, the new
--|   element is inserted at the head of the list.
--|
--|   Examples:
--|   * `[1, 2, 3].insert 0 = [0, 1, 2, 3]`
--|   …
-- total

--| def List.insertIdx.{u} {α : Type u} (xs : List α) (i : Nat) (a : α) : List α
--|   Inserts an element into a list at the specified index. If the index is greater than the length
--|   of the list, then the list is returned unmodified.
--|
--|   In other words, the new element is inserted into the list `l` after the first `i` elements of
--|   `l`.
--|
--|   Examples:
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
declare_well_defined {α : Type _} (xs : List α) (i : Nat) (a : α) :
    xs.insertIdx i a if i ≤ xs.length

--| def List.erase.{u_1} {α : Type u_1} [BEq α] : List α → α → List α
--|   Removes the first occurrence of `a` from `l`. If `a` does not occur in `l`, the list is
--|   returned unmodified.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[1, 5, 3, 2, 5].erase 5 = [1, 3, 2, 5]`
--|   * `[1, 5, 3, 2, 5].erase 6 = [1, 5, 3, 2, 5]`
-- total

--| def List.eraseP.{u} {α : Type u} (p : α → Bool) : List α → List α
--|   Removes the first element of a list for which `p` returns `true`. If no element satisfies `p`,
--|   then the list is returned unchanged.
--|
--|   Examples:
--|   * `[2, 1, 2, 1, 3, 4].eraseP (· < 2) = [2, 2, 1, 3, 4]`
--|   * `[2, 1, 2, 1, 3, 4].eraseP (· > 2) = [2, 1, 2, 1, 4]`
--|   * `[2, 1, 2, 1, 3, 4].eraseP (· > 8) = [2, 1, 2, 1, 3, 4]`
-- total

--| def List.eraseIdx.{u} {α : Type u} (l : List α) (i : Nat) : List α
--|   Removes the element at the specified index. If the index is out of bounds, the list is
--|   returned unmodified.
--|
--|   `O(i)`.
--|
--|   Examples:
--|   * `[0, 1, 2, 3, 4].eraseIdx 0 = [1, 2, 3, 4]`
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the list unchanged.
declare_well_defined {α : Type _} (l : List α) (i : Nat) :
    l.eraseIdx i if i < l.length

--| def List.find?.{u} {α : Type u} (p : α → Bool) : List α → Option α
--|   Returns the first element of the list for which the predicate `p` returns `true`, or `none` if
--|   no such element is found.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].find? (· < 5) = some 1`
--|   * `[7, 6, 5, 8, 1, 2, 6].find? (· < 1) = none`
-- total

--| def List.findSome?.{u, v} {α : Type u} {β : Type v} (f : α → Option β) : List α → Option β
--|   Returns the first non-`none` result of applying `f` to each element of the list in order.
--|   Returns `none` if `f` returns `none` for all elements of the list.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findSome? (fun x => if x < 5 then some (10 * x) else none) = some 10`
--|   * `[7, 6, 5, 8, 1, 2, 6].findSome? (fun x => if x < 1 then some (10 * x) else none) = none`
-- total

--| def List.findRev?.{u} {α : Type u} (p : α → Bool) : List α → Option α
--|   Returns the last element of the list for which the predicate `p` returns `true`, or `none` if
--|   no such element is found.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findRev? (· < 5) = some 2`
--|   * `[7, 6, 5, 8, 1, 2, 6].findRev? (· < 1) = none`
-- total

--| def List.findSomeRev?.{u, v} {α : Type u} {β : Type v} (f : α → Option β) :
--|    List α → Option β
--|   Returns the last non-`none` result of applying `f` to each element of the list in order.
--|   Returns `none` if `f` returns `none` for all elements of the list.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findSomeRev? (fun x => if x < 5 then some (10 * x) else none) = some
--|   …
-- total

--| def List.findIdx.{u} {α : Type u} (p : α → Bool) (l : List α) : Nat
--|   Returns the index of the first element for which `p` returns `true`, or the length of the list
--|   if there is no such element.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findIdx (· < 5) = 4`
--|   * `[7, 6, 5, 8, 1, 2, 6].findIdx (· < 1) = 7`
-- `l.length` if no element satisfies `p`.
declare_well_defined {α : Type _} (p : α → Bool) (l : List α) : l.findIdx p if
    l.any p

--| def List.findIdx.go.{u} {α : Type u} (p : α → Bool) : List α → Nat → Nat
--|   Auxiliary for `findIdx`: `findIdx.go p l n = findIdx p l + n`
-- skip: implementation detail of `List.findIdx`

--| def List.idxOf.{u} {α : Type u} [BEq α] (a : α) : List α → Nat
--|   Returns the index of the first element equal to `a`, or the length of the list if no element
--|   is equal to `a`.
--|
--|   Examples:
--|   * `["carrot", "potato", "broccoli"].idxOf "carrot" = 0`
--|   * `["carrot", "potato", "broccoli"].idxOf "broccoli" = 2`
--|   * `["carrot", "potato", "broccoli"].idxOf "tomato" = 3`
--|   * `["carrot", "potato", "broccoli"].idxOf "anything else" = 3`
-- `l.length` if `a` does not occur.
-- The body tests `x == a`, `contains` tests `a == x`: they agree only for a symmetric `BEq`.
declare_well_defined {α : Type _} [BEq α] (a : α) (l : List α) : l.idxOf a if
    l.any (· == a)

--| def List.findIdx?.{u} {α : Type u} (p : α → Bool) (l : List α) : Option Nat
--|   Returns the index of the first element for which `p` returns `true`, or `none` if there is no
--|   such element.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findIdx (· < 5) = some 4`
--|   * `[7, 6, 5, 8, 1, 2, 6].findIdx (· < 1) = none`
-- total

--| def List.findIdx?.go.{u} {α : Type u} (p : α → Bool) : List α → Nat → Option Nat
-- total

--| def List.idxOf?.{u} {α : Type u} [BEq α] (a : α) : List α → Option Nat
--|   Returns the index of the first element equal to `a`, or `none` if no element is equal to `a`.
--|
--|   Examples:
--|   * `["carrot", "potato", "broccoli"].idxOf? "carrot" = some 0`
--|   * `["carrot", "potato", "broccoli"].idxOf? "broccoli" = some 2`
--|   * `["carrot", "potato", "broccoli"].idxOf? "tomato" = none`
--|   * `["carrot", "potato", "broccoli"].idxOf? "anything else" = none`
-- total

--| def List.findFinIdx?.{u} {α : Type u} (p : α → Bool) (l : List α) : Option (Fin l.length)
--|   Returns the index of the first element for which `p` returns `true`, or `none` if there is no
--|   such element. The index is returned as a `Fin`, which guarantees that it is in bounds.
--|
--|   Examples:
--|   * `[7, 6, 5, 8, 1, 2, 6].findFinIdx? (· < 5) = some (4 : Fin 7)`
--|   * `[7, 6, 5, 8, 1, 2, 6].findFinIdx? (· < 1) = none`
-- total

--| def List.findFinIdx?.go.{u} {α : Type u} (p : α → Bool) (l l' : List α) (i : Nat)
--|    (h : l'.length + i = l.length) : Option (Fin l.length)
-- total

--| def List.finIdxOf?.{u} {α : Type u} [BEq α] (a : α) (l : List α) : Option (Fin l.length)
--|   Returns the index of the first element equal to `a`, or the length of the list if no element
--|   is equal to `a`. The index is returned as a `Fin`, which guarantees that it is in bounds.
--|
--|   Examples:
--|   * `["carrot", "potato", "broccoli"].finIdxOf? "carrot" = some 0`
--|   * `["carrot", "potato", "broccoli"].finIdxOf? "broccoli" = some 2`
--|   * `["carrot", "potato", "broccoli"].finIdxOf? "tomato" = none`
--|   * `["carrot", "potato", "broccoli"].finIdxOf? "anything else" = none`
-- total

--| def List.countP.{u} {α : Type u} (p : α → Bool) (l : List α) : Nat
--|   Counts the number of elements in the list `l` that satisfy the Boolean predicate `p`.
--|
--|   Examples:
--|   * `[1, 2, 3, 4, 5].countP (· % 2 == 0) = 2`
--|   * `[1, 2, 3, 4, 5].countP (· < 5) = 4`
--|   * `[1, 2, 3, 4, 5].countP (· > 5) = 0`
-- Tagged below `countP.go`, whose tag its check needs.

--| def List.countP.go.{u} {α : Type u} (p : α → Bool) : List α → Nat → Nat
--|   Auxiliary for `countP`: `countP.go p l acc = countP p l + acc`.
-- `p` is only applied to the elements of `l`.
declare_well_defined {α : Type _} (p : α → Bool) (l : List α) (acc : Nat) :
  List.countP.go p l acc if ∀ x ∈ l, DefinedAt (p x)

-- As `countP.go`.
declare_well_defined {α : Type _} (p : α → Bool) (l : List α) :
  l.countP p if ∀ x ∈ l, DefinedAt (p x)

--| def List.count.{u} {α : Type u} [BEq α] (a : α) : List α → Nat
--|   Counts the number of times an element occurs in a list.
--|
--|   Examples:
--|   * `[1, 1, 2, 3, 5].count 1 = 2`
--|   * `[1, 1, 2, 3, 5].count 5 = 1`
--|   * `[1, 1, 2, 3, 5].count 4 = 0`
-- total

--| def List.lookup.{u, v} {α : Type u} {β : Type v} [BEq α] : α → List (α × β) → Option β
--|   Treats the list as an association list that maps keys to values, returning the first value
--|   whose key is equal to the specified key.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[(1, "one"), (3, "three"), (3, "other")].lookup 3 = some "three"`
--|   * `[(1, "one"), (3, "three"), (3, "other")].lookup 2 = none`
-- total

--| def List.isPerm.{u} {α : Type u} [BEq α] : List α → List α → Bool
--|   Returns `true` if `l₁` and `l₂` are permutations of each other. `O(|l₁| * |l₂|)`.
--|
--|   The relation `List.Perm` is a logical characterization of permutations. When the `BEq α`
--|   instance corresponds to `DecidableEq α`, `isPerm l₁ l₂ ↔ l₁ ~ l₂` (use the theorem
--|   `isPerm_iff`).
-- total

--| def List.any.{u} {α : Type u} (l : List α) (p : α → Bool) : Bool
--|   Returns `true` if `p` returns `true` for any element of `l`.
--|
--|   `O(|l|)`. Short-circuits upon encountering the first `true`.
--|
--|   Examples:
--|   * `[2, 4, 6].any (· % 2 = 0) = true`
--|   * `[2, 4, 6].any (· % 2 = 1) = false`
--|   …
-- total

--| def List.all.{u} {α : Type u} : List α → (α → Bool) → Bool
--|   Returns `true` if `p` returns `true` for every element of `l`.
--|
--|   `O(|l|)`. Short-circuits upon encountering the first `false`.
--|
--|   Examples:
--|   * `[a, b, c].all p = (p a && (p b && p c))`
--|   * `[2, 4, 6].all (· % 2 = 0) = true`
--|   * `[2, 4, 5, 6].all (· % 2 = 0) = false`
-- total

--| def List.or (bs : List Bool) : Bool
--|   Returns `true` if `true` is an element of the list `bs`.
--|
--|   `O(|bs|)`. Short-circuits at the first `true` value.
--|
--|   * `[true, true, true].or = true`
--|   * `[true, false, true].or = true`
--|   * `[false, false, false].or = false`
--|   …
-- total

--| def List.and (bs : List Bool) : Bool
--|   Returns `true` if every element of `bs` is the value `true`.
--|
--|   `O(|bs|)`. Short-circuits at the first `false` value.
--|
--|   * `[true, true, true].and = true`
--|   * `[true, false, true].and = false`
--|   * `[true, false, false].and = false`
--|   * `[].and = true`
-- total

--| def List.zipWith.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
--|    (xs : List α) (ys : List β) : List γ
--|   Applies a function to the corresponding elements of two lists, stopping at the end of the
--|   shorter list.
--|
--|   `O(min |xs| |ys|)`.
--|
--|   Examples:
--|   * `[1, 2].zipWith (· + ·) [5, 6] = [6, 8]`
--|   …
-- total

--| def List.zip.{u, v} {α : Type u} {β : Type v} : List α → List β → List (α × β)
--|   Combines two lists into a list of pairs in which the first and second components are the
--|   corresponding elements of each list. The resulting list is the length of the shorter of the
--|   input lists.
--|
--|   `O(min |xs| |ys|)`.
--|
--|   Examples:
--|   …
-- total

--| def List.zipWithAll.{u, v, w} {α : Type u} {β : Type v} {γ : Type w}
--|    (f : Option α → Option β → γ) : List α → List β → List γ
--|   Applies a function to the corresponding elements of both lists, stopping when there are no
--|   more elements in either list. If one list is shorter than the other, the function is passed
--|   `none` for the missing elements.
--|
--|   Examples:
--|   * `[1, 6].zipWithAll min [5, 2] = [some 1, some 2]`
--|   * `[1, 2, 3].zipWithAll Prod.mk [5, 6] = [(some 1, some 5), (some 2, some 6), (some 3, none)]`
--|   * `[x₁, x₂].zipWithAll f [y] = [f (some x₁) (some y), f (some x₂) none]`
-- total

--| def List.unzip.{u, v} {α : Type u} {β : Type v} (l : List (α × β)) : List α × List β
--|   Separates a list of pairs into two lists that contain the respective first and second
--|   components.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[("Monday", 1), ("Tuesday", 2)].unzip = (["Monday", "Tuesday"], [1, 2])`
--|   …
-- total

--| def List.sum.{u_1} {α : Type u_1} [Add α] [Zero α] : List α → α
--|   Computes the sum of the elements of a list.
--|
--|   Examples:
--|   * `[a, b, c].sum = a + (b + (c + 0))`
--|   * `[1, 2, 5].sum = 8`
-- total

--| def List.prod.{u_1} {α : Type u_1} [Mul α] [One α] : List α → α
--|   Computes the product of the elements of a list.
--|
--|   Examples:
--|   * `[a, b, c].prod = a * (b * (c * 1))`
--|   * `[1, 2, 5].prod = 10`
-- total

--| def List.range (n : Nat) : List Nat
--|   Returns a list of the numbers from `0` to `n` exclusive, in increasing order.
--|
--|   `O(n)`.
--|
--|   Examples:
--|   * `range 5 = [0, 1, 2, 3, 4]`
--|   * `range 0 = []`
--|   * `range 2 = [0, 1]`
-- total

--| def List.range.loop : Nat → List Nat → List Nat
-- total

--| def List.range' (start len : Nat) (step : Nat := 1) : List Nat
--|   Returns a list of the numbers with the given length `len`, starting at `start` and increasing
--|   by `step` at each element.
--|
--|   In other words, `List.range' start len step` is `[start, start+step, ...,
--|   start+(len-1)*step]`.
--|
--|   Examples:
--|   …
-- total

--| def List.zipIdx.{u} {α : Type u} (l : List α) (n : Nat := 0) : List (α × Nat)
--|   Pairs each element of a list with its index, optionally starting from an index other than `0`.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[a, b, c].zipIdx = [(a, 0), (b, 1), (c, 2)]`
--|   * `[a, b, c].zipIdx 5 = [(a, 5), (b, 6), (c, 7)]`
-- total

--| def List.min?.{u} {α : Type u} [Min α] : List α → Option α
--|   Returns the smallest element of the list if it is not empty, or `none` if it is empty.
--|
--|   Examples:
--|   * `[].min? = none`
--|   * `[4].min? = some 4`
--|   * `[1, 4, 2, 10, 6].min? = some 1`
-- total

--| def List.min.{u} {α : Type u} [Min α] (l : List α) (h : l ≠ []) : α
--|   Returns the smallest element of a non-empty list.
--|
--|   Examples:
--|   * `[4].min (by decide) = 4`
--|   * `[1, 4, 2, 10, 6].min (by decide) = 1`
-- total

--| def List.max?.{u} {α : Type u} [Max α] : List α → Option α
--|   Returns the largest element of the list if it is not empty, or `none` if it is empty.
--|
--|   Examples:
--|   * `[].max? = none`
--|   * `[4].max? = some 4`
--|   * `[1, 4, 2, 10, 6].max? = some 10`
-- total

--| def List.max.{u} {α : Type u} [Max α] (l : List α) (h : l ≠ []) : α
--|   Returns the largest element of a non-empty list.
--|
--|   Examples:
--|   * `[4].max (by decide) = 4`
--|   * `[1, 4, 2, 10, 6].max (by decide) = 10`
-- total

--| def List.intersperse.{u} {α : Type u} (sep : α) (l : List α) : List α
--|   Alternates the elements of `l` with `sep`.
--|
--|   `O(|l|)`.
--|
--|   `List.intercalate` is a similar function that alternates a separator list with elements of a
--|   list of lists.
--|
--|   …
-- total

--| def List.intercalate.{u} {α : Type u} (sep : List α) (xs : List (List α)) : List α
--|   Alternates the lists in `xs` with the separator `sep`, appending them. The resulting list is
--|   flattened.
--|
--|   `O(|xs|)`.
--|
--|   `List.intersperse` is a similar function that alternates a separator element with the elements
--|   of a list.
--|   …
-- total

--| def List.eraseDupsBy.{u_1} {α : Type u_1} (r : α → α → Bool) (as : List α) : List α
--|   Erases duplicated elements in the list, using a given comparison function, keeping the first
--|   occurrence of duplicated elements.
--|
--|   `O(|l|^2)`.
--|
--|   Examples:
--|   * `[1, 3, 4, 2, 1, 5].eraseDupsBy (· % 3 == · % 3) = [1, 3, 2]`
-- total

--| def List.eraseDupsBy.loop.{u_1} {α : Type u_1} (r : α → α → Bool) :
--|    List α → List α → List α
-- total

--| def List.eraseDups.{u_1} {α : Type u_1} [BEq α] (as : List α) : List α
--|   Erases duplicated elements in the list, keeping the first occurrence of duplicated elements.
--|
--|   `O(|l|^2)`.
--|
--|   Examples:
--|   * `[1, 3, 2, 2, 3, 5].eraseDups = [1, 3, 2, 5]`
--|   * `["red", "green", "green", "blue"].eraseDups = ["red", "green", "blue"]`
-- total

--| def List.eraseRepsBy.{u_1} {α : Type u_1} (r : α → α → Bool) : List α → List α
--|   Erases repeated elements, using a given comparison function, keeping the first element of each
--|   run.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   * `[1, 3, 2, 2, 2, 3, 3, 7].eraseRepsBy (· % 4 == · % 5) = [1, 3, 2, 3]`
-- total

--| def List.eraseRepsBy.loop.{u_1} {α : Type u_1} (r : α → α → Bool) :
--|    α → List α → List α → List α
-- total

--| def List.eraseReps.{u_1} {α : Type u_1} [BEq α] (as : List α) : List α
--|   Erases repeated elements, keeping the first element of each run.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   * `[1, 3, 2, 2, 2, 3, 3, 5].eraseReps = [1, 3, 2, 3, 5]`
-- total

--| def List.span.{u} {α : Type u} (p : α → Bool) (as : List α) : List α × List α
--|   Splits a list into the longest initial segment for which `p` returns `true`, paired with the
--|   remainder of the list.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[6, 8, 9, 5, 2, 9].span (· > 5) = ([6, 8, 9], [5, 2, 9])`
--|   …
-- total

--| def List.span.loop.{u} {α : Type u} (p : α → Bool) : List α → List α → List α × List α
-- total

--| def List.splitBy.{u} {α : Type u} (R : α → α → Bool) : List α → List (List α)
--|   Splits a list into the longest segments in which each pair of adjacent elements are related by
--|   `R`.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[1, 1, 2, 2, 2, 3, 2].splitBy (· == ·) = [[1, 1], [2, 2, 2], [3], [2]]`
--|   …
-- total

--| def List.splitBy.loop.{u} {α : Type u} (R : α → α → Bool) :
--|    List α → α → List α → List (List α) → List (List α)
--|   The arguments of `splitBy.loop l b g gs` represent the following:
--|
--|   - `l : List α` are the elements which we still need to split.
--|   - `b : α` is the previous element for which a comparison was performed.
--|   - `r : List α` is the group currently being assembled, in **reverse order**.
--|   - `acc : List (List α)` is all of the groups that have been completed, in **reverse order**.
-- total

--| def List.removeAll.{u} {α : Type u} [BEq α] (xs ys : List α) : List α
--|   Removes all elements of `xs` that are present in `ys`.
--|
--|   `O(|xs| * |ys|)`.
--|
--|   Examples:
--|   * `[1, 1, 5, 1, 2, 4, 5].removeAll [1, 2, 2] = [5, 4, 5]`
--|   * `[1, 2, 3, 2].removeAll [] = [1, 2, 3, 2]`
--|   * `[1, 2, 3, 2].removeAll [3] = [1, 2, 2]`
-- total

--| def List.mapTR.{u, v} {α : Type u} {β : Type v} (f : α → β) (as : List α) : List β
--|   Applies a function to each element of the list, returning the resulting list of values.
--|
--|   `O(|l|)`. This is the tail-recursive variant of `List.map`, used in runtime code.
--|
--|   Examples:
--|   * `[a, b, c].mapTR f = [f a, f b, f c]`
--|   * `[].mapTR Nat.succ = []`
--|   …
-- skip: runtime implementation

--| def List.mapTR.loop.{u, v} {α : Type u} {β : Type v} (f : α → β) :
--|    List α → List β → List β
-- skip: runtime implementation

--| def List.filterTR.{u} {α : Type u} (p : α → Bool) (as : List α) : List α
--|   Returns the list of elements in `l` for which `p` returns `true`.
--|
--|   `O(|l|)`. This is a tail-recursive version of `List.filter`, used at runtime.
--|
--|   Examples:
--|   * `[1, 2, 5, 2, 7, 7].filterTR (· > 2)  = [5, 7, 7]`
--|   * `[1, 2, 5, 2, 7, 7].filterTR (fun _ => false) = []`
--|   * `[1, 2, 5, 2, 7, 7].filterTR (fun _ => true) = * [1, 2, 5, 2, 7, 7]`
-- skip: runtime implementation

--| def List.filterTR.loop.{u} {α : Type u} (p : α → Bool) : List α → List α → List α
-- skip: runtime implementation

--| def List.replicateTR.{u} {α : Type u} (n : Nat) (a : α) : List α
--|   Creates a list that contains `n` copies of `a`.
--|
--|   This is a tail-recursive version of `List.replicate`.
--|
--|   * `List.replicateTR 5 "five" = ["five", "five", "five", "five", "five"]`
--|   * `List.replicateTR 0 "zero" = []`
--|   * `List.replicateTR 2 ' ' = [' ', ' ']`
-- skip: runtime implementation

--| def List.replicateTR.loop.{u} {α : Type u} (a : α) : Nat → List α → List α
-- skip: runtime implementation

--| def List.leftpadTR.{u} {α : Type u} (n : Nat) (a : α) (l : List α) : List α
--|   Pads `l : List α` on the left with repeated occurrences of `a : α` until it is of length `n`.
--|   If `l` already has at least `n` elements, it is returned unmodified.
--|
--|   This is a tail-recursive version of `List.leftpad`, used at runtime.
--|
--|   Examples:
--|   * `[1, 2, 3].leftPadTR 5 0 = [0, 0, 1, 2, 3]`
--|   …
-- skip: runtime implementation

--| def List.unzipTR.{u, v} {α : Type u} {β : Type v} (l : List (α × β)) : List α × List β
--|   Separates a list of pairs into two lists that contain the respective first and second
--|   components.
--|
--|   `O(|l|)`. This is a tail-recursive version of `List.unzip` that's used at runtime.
--|
--|   Examples:
--|   * `[("Monday", 1), ("Tuesday", 2)].unzipTR = (["Monday", "Tuesday"], [1, 2])`
--|   …
-- skip: runtime implementation

--| def List.range'TR (s n : Nat) (step : Nat := 1) : List Nat
--|   Returns a list of the numbers with the given length `len`, starting at `start` and increasing
--|   by `step` at each element.
--|
--|   In other words, `List.range'TR start len step` is `[start, start+step, ...,
--|   start+(len-1)*step]`.
--|
--|   This is a tail-recursive version of `List.range'`.
--|   …
-- skip: runtime implementation

--| def List.range'TR.go (step : Nat) : Nat → Nat → List Nat → List Nat
--|   Auxiliary for `range'TR`: `range'TR.go n e = [e-n, ..., e-1] ++ acc`.
-- skip: runtime implementation

--| def List.intersperseTR.{u} {α : Type u} (sep : α) (l : List α) : List α
--|   Alternates the elements of `l` with `sep`.
--|
--|   `O(|l|)`.
--|
--|   This is a tail-recursive version of `List.intersperse`, used at runtime.
--|
--|   Examples:
--|   …
-- skip: runtime implementation

/-! ## Tags of operations not declared in this module -/
