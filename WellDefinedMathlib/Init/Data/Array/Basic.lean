module

public import Init.Data.Array.Basic
import all Init.Data.Array.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Set
public import WellDefinedMathlib.Init.Data.List.ToArrayImpl
public import WellDefinedMathlib.Init.GetElem

/-!
# Well-definedness tags for `Init.Data.Array.Basic`

Mirror of `Init.Data.Array.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Array.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Array.instMembership.{u} {α : Type u} : Membership α (Array α)

--| def Array.usize.{u} {α : Type u} (xs : Array α) : USize
--|   Returns the size of the array as a platform-native unsigned integer.
--|
--|   This is a low-level version of `Array.size` that directly queries the runtime system's
--|   representation of arrays. While this is not provable, `Array.usize` always returns the exact
--|   size of the array since the implementation only supports arrays of size less than
--|   `USize.size`.
-- skip: machine numbers

--| def Array.uget.{u} {α : Type u} (xs : Array α) (i : USize) (h : i.toNat < xs.size) : α
--|   Low-level indexing operator which is as fast as a C array read.
--|
--|   This avoids overhead due to unboxing a `Nat` used as an index.
-- total

--| opaque Array.ugetBorrowed.{u} {α : Type u} (xs : Array α) (i : USize)
--|    (h : i.toNat < xs.size) : α
--|   Version of `Array.uget` that does not increment the reference count of its result.
--|
--|   This is only intended for direct use by the compiler.
-- total

--| def Array.uset.{u} {α : Type u} (xs : Array α) (i : USize) (v : α)
--|    (h : i.toNat < xs.size) : Array α
--|   Low-level modification operator which is as fast as a C array write. The modification is
--|   performed in-place when the reference to the array is unique.
--|
--|   This avoids overhead due to unboxing a `Nat` used as an index.
-- total

--| def Array.pop.{u} {α : Type u} (xs : Array α) : Array α
--|   Removes the last element of an array. If the array is empty, then it is returned unmodified.
--|   The modification is performed in-place when the reference to the array is unique.
--|
--|   Examples:
--|   * `#[1, 2, 3].pop = #[1, 2]`
--|   * `#["orange", "yellow"].pop = #["orange"]`
--|   * `(#[] : Array String).pop = #[]`
-- Questionable: on `#[]` this documentedly returns `#[]`.
declare_well_defined {α : Type _} (xs : Array α) : xs.pop if xs.size ≠ 0 by
  · intro h'
    apply h_wd
    simp [Array.size, h']

--| def Array.markLinear.{u} {α : Type u} (xs : Array α) : Array α
--|   Marks an array as linear, which is a no-op logically.
--|
--|   At runtime the array is first made unique, copying it if the reference is not already unique,
--|   and then marked. If the environment variable `LEAN_ABORT_ON_NONLINEAR` is set, every non-
--|   linear use from that point on causes a panic instead of a silent copy.
--|
--|   To debug where the non-linearity is coming from you can set a breakpoint on
--|   `lean_internal_panic`.
-- skip: runtime (no-op logically)

--| def Array.propagateMark.{u, v} {α : Type u} {β : Type v} (xs : Array α) (ys : Array β) :
--|    Array β
--|   Returns `ys`, propagating the linearity marker of `xs` onto it. This is a no-op logically.
--|
--|   See also `Array.markLinear`.
-- skip: runtime (no-op logically)

--| def Array.replicate.{u} {α : Type u} (n : Nat) (v : α) : Array α
--|   Creates an array that contains `n` repetitions of `v`.
--|
--|   The corresponding `List` function is `List.replicate`.
--|
--|   Examples:
--|   * `Array.replicate 2 true = #[true, true]`
--|   * `Array.replicate 3 () = #[(), (), ()]`
--|   * `Array.replicate 0 "anything" = #[]`
-- total

--| def Array.swap.{u} {α : Type u} (xs : Array α) (i j : Nat)
--|    (hi : i < xs.size := by get_elem_tactic) (hj : j < xs.size := by get_elem_tactic) :
--|    Array α
--|   Swaps two elements of an array. The modification is performed in-place when the reference to
--|   the array is unique.
--|
--|   Examples:
--|   * `#["red", "green", "blue", "brown"].swap 0 3 = #["brown", "green", "blue", "red"]`
--|   * `#["red", "green", "blue", "brown"].swap 0 2 = #["blue", "green", "red", "brown"]`
--|   * `#["red", "green", "blue", "brown"].swap 1 2 = #["red", "blue", "green", "brown"]`
--|   * `#["red", "green", "blue", "brown"].swap 3 0 = #["brown", "green", "blue", "red"]`
-- total

--| def Array.swapIfInBounds.{u} {α : Type u} (xs : Array α) (i j : Nat) : Array α
--|   Swaps two elements of an array, returning the array unchanged if either index is out of
--|   bounds. The modification is performed in-place when the reference to the array is unique.
--|
--|   Examples:
--|   * `#["red", "green", "blue", "brown"].swapIfInBounds 0 3 = #["brown", "green", "blue", "red"]`
--|   * `#["red", "green", "blue", "brown"].swapIfInBounds 0 2 = #["blue", "green", "red", "brown"]`
--|   * `#["red", "green", "blue", "brown"].swapIfInBounds 1 2 = #["red", "blue", "green", "brown"]`
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i j : Nat) :
    xs.swapIfInBounds i j if [i < xs.size, j < xs.size]

--| instance Array.instGetElemUSizeLtNatToNatSize.{u} {α : Type u} :
--|    GetElem (Array α) USize α fun xs i ↦ i.toNat < xs.size

--| instance Array.instEmptyCollection.{u} {α : Type u} : EmptyCollection (Array α)

--| def Array.isEmpty.{u} {α : Type u} (xs : Array α) : Bool
--|   Checks whether an array is empty.
--|
--|   An array is empty if its size is `0`.
--|
--|   Examples:
--|   * `(#[] : Array String).isEmpty = true`
--|   * `#[1, 2].isEmpty = false`
--|   * `#[()].isEmpty = false`
-- total

--| def Array.isEqvAux.{u} {α : Type u} (xs ys : Array α) (hsz : xs.size = ys.size)
--|    (p : α → α → Bool) (i : Nat) : i ≤ xs.size → Bool
-- total

--| def Array.isEqv.{u} {α : Type u} (xs ys : Array α) (p : α → α → Bool) : Bool
--|   Returns `true` if `as` and `bs` have the same length and they are pairwise related by `eqv`.
--|
--|   Short-circuits at the first non-related pair of elements.
--|
--|   Examples:
--|   * `#[1, 2, 3].isEqv #[2, 3, 4] (· < ·) = true`
--|   * `#[1, 2, 3].isEqv #[2, 2, 4] (· < ·) = false`
--|   * `#[1, 2, 3].isEqv #[2, 3] (· < ·) = false`
-- total

--| instance Array.instBEq.{u} {α : Type u} [BEq α] : BEq (Array α)

--| def Array.ofFn.{u} {α : Type u} {n : Nat} (f : Fin n → α) : Array α
--|   Creates an array by applying `f` to each potential index in order, starting at `0`.
--|
--|   Examples:
--|   * `Array.ofFn (n := 3) toString = #["0", "1", "2"]`
--|   * `Array.ofFn (fun i => #["red", "green", "blue"].get i.val i.isLt) = #["red", "green",
--|   "blue"]`
-- total

--| def Array.ofFn.go.{u} {α : Type u} {n : Nat} (f : Fin n → α) (acc : Array α) (i : Nat) :
--|    i ≤ n → Array α
--|   Auxiliary for `ofFn`. `ofFn.go f acc i h = acc ++ #[f (n - i), ..., f(n - 1)]`
-- total

--| def Array.range (n : Nat) : Array Nat
--|   Constructs an array that contains all the numbers from `0` to `n`, exclusive.
--|
--|   Examples:
--|   * `Array.range 5 := #[0, 1, 2, 3, 4]`
--|   * `Array.range 0 := #[]`
--|   * `Array.range 1 := #[0]`
-- total

--| def Array.range' (start size : Nat) (step : Nat := 1) : Array Nat
--|   Constructs an array of numbers of size `size`, starting at `start` and increasing by `step` at
--|   each element.
--|
--|   In other words, `Array.range' start size step` is `#[start, start+step, ...,
--|   start+(len-1)*step]`.
--|
--|   Examples:
--|   …
-- total

--| def Array.singleton.{u} {α : Type u} (v : α) : Array α
--|   Constructs a single-element array that contains `v`.
--|
--|   Examples:
--|   * `Array.singleton 5 = #[5]`
--|   * `Array.singleton "one" = #["one"]`
-- total

--| def Array.back!.{u} {α : Type u} [Inhabited α] (xs : Array α) : α
--|   Returns the last element of an array, or panics if the array is empty.
--|
--|   Safer alternatives include `Array.back`, which requires a proof the array is non-empty, and
--|   `Array.back?`, which returns an `Option`.
-- Panics (value `default`) on `#[]`.
declare_well_defined {α : Type _} [Inhabited α] (xs : Array α) : xs.back! if
    xs.size ≠ 0

--| def Array.back.{u} {α : Type u} (xs : Array α) (h : 0 < xs.size := by get_elem_tactic) : α
--|   Returns the last element of an array, given a proof that the array is not empty.
--|
--|   See `Array.back!` for the version that panics if the array is empty, or `Array.back?` for the
--|   version that returns an option.
-- total

--| def Array.back?.{u} {α : Type u} (xs : Array α) : Option α
--|   Returns the last element of an array, or `none` if the array is empty.
--|
--|   See `Array.back!` for the version that panics if the array is empty, or `Array.back` for the
--|   version that requires a proof the array is non-empty.
-- total

--| def Array.swapAt.{u} {α : Type u} (xs : Array α) (i : Nat) (v : α)
--|    (hi : i < xs.size := by get_elem_tactic) : α × Array α
--|   Swaps a new element with the element at the given index.
--|
--|   Returns the value formerly found at `i`, paired with an array in which the value at `i` has
--|   been replaced with `v`.
--|
--|   Examples:
--|   * `#["spinach", "broccoli", "carrot"].swapAt 1 "pepper" = ("broccoli", #["spinach", "pepper",
--|   …
-- total

--| def Array.swapAt!.{u} {α : Type u} (xs : Array α) (i : Nat) (v : α) : α × Array α
--|   Swaps a new element with the element at the given index. Panics if the index is out of bounds.
--|
--|   Returns the value formerly found at `i`, paired with an array in which the value at `i` has
--|   been replaced with `v`.
--|
--|   Examples:
--|   * `#["spinach", "broccoli", "carrot"].swapAt! 1 "pepper" = (#["spinach", "pepper", "carrot"],
--|   …
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (v : α) :
    xs.swapAt! i v if i < xs.size

--| def Array.shrink.{u} {α : Type u} (xs : Array α) (n : Nat) : Array α
--|   Returns the first `n` elements of an array. The resulting array is produced by repeatedly
--|   calling `Array.pop`. If `n` is greater than the size of the array, it is returned unmodified.
--|
--|   If the reference to the array is unique, then this function uses in-place modification.
--|
--|   Examples:
--|   * `#[0, 1, 2, 3, 4].shrink 2 = #[0, 1]`
--|   …
-- total

--| abbrev Array.take.{u} {α : Type u} (xs : Array α) (i : Nat) : Array α
--|   Returns a new array that contains the first `i` elements of `xs`. If `xs` has fewer than `i`
--|   elements, the new array contains all the elements of `xs`.
--|
--|   The returned array is always a new array, even if it contains the same elements as the input
--|   array.
--|
--|   Examples:
--|   …
-- total

--| abbrev Array.drop.{u} {α : Type u} (xs : Array α) (i : Nat) : Array α
--|   Removes the first `i` elements of `xs`. If `xs` has fewer than `i` elements, the new array is
--|   empty.
--|
--|   The returned array is always a new array, even if it contains the same elements as the input
--|   array.
--|
--|   Examples:
--|   …
-- total

--| def Array.modifyMUnsafe.{u, u_1} {α : Type u} {m : Type u → Type u_1} [Monad m]
--|    (xs : Array α) (i : Nat) (f : α → m α) : m (Array α)
-- skip: monadic

--| def Array.modifyM.{u, u_1} {α : Type u} {m : Type u → Type u_1} [Monad m] (xs : Array α)
--|    (i : Nat) (f : α → m α) : m (Array α)
--|   Replaces the element at the given index, if it exists, with the result of applying the monadic
--|   function `f` to it. If the index is invalid, the array is returned unmodified and `f` is not
--|   called.
--|
--|   Examples:
--|   ```lean example
--|   #eval #[1, 2, 3, 4].modifyM 2 fun x => do
--|   …
-- skip: monadic

--| def Array.modify.{u} {α : Type u} (xs : Array α) (i : Nat) (f : α → α) : Array α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|   If the index is invalid, the array is returned unmodified.
--|
--|   Examples:
--|   * `#[1, 2, 3].modify 0 (· * 10) = #[10, 2, 3]`
--|   * `#[1, 2, 3].modify 2 (· * 10) = #[1, 2, 30]`
--|   * `#[1, 2, 3].modify 3 (· * 10) = #[1, 2, 3]`
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (f : α → α) :
    xs.modify i f if i < xs.size

--| def Array.modifyOp.{u} {α : Type u} (xs : Array α) (idx : Nat) (f : α → α) : Array α
--|   Replaces the element at the given index, if it exists, with the result of applying `f` to it.
--|   If the index is invalid, the array is returned unmodified.
--|
--|   Examples:
--|   * `#[1, 2, 3].modifyOp 0 (· * 10) = #[10, 2, 3]`
--|   * `#[1, 2, 3].modifyOp 2 (· * 10) = #[1, 2, 30]`
--|   * `#[1, 2, 3].modifyOp 3 (· * 10) = #[1, 2, 3]`
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) (f : α → α) :
    xs.modifyOp i f if i < xs.size

--| def Array.forIn'Unsafe.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (as : Array α) (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β
--|   We claim this unsafe implementation is correct because an array cannot have more than
--|   `USize.size` elements in our runtime.
--|
--|   This kind of low level trick can be removed with a little bit of compiler support. For
--|   example, if the compiler simplifies `as.size < USize.size` to true.
-- skip: monadic

--| def Array.forIn'.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (as : Array α) (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β
--|   Reference implementation for `forIn'`
-- skip: monadic

--| def Array.forIn'.loop.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (as : Array α) (f : (a : α) → a ∈ as → β → m (ForInStep β)) (i : Nat)
--|    (h : i ≤ as.size) (b : β) : m β
-- skip: monadic

--| instance Array.instForIn'InferInstanceMembershipOfMonad.{u, u_1, u_2} {α : Type u}
--|    {m : Type u_1 → Type u_2} [Monad m] : ForIn' m (Array α) α inferInstance

--| def Array.foldlMUnsafe.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : β → α → m β) (init : β) (as : Array α) (start : Nat := 0)
--|    (stop : Nat := as.size) : m β
--|   See comment at `forIn'Unsafe`
-- skip: monadic

--| def Array.foldlM.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : β → α → m β) (init : β) (as : Array α) (start : Nat := 0)
--|    (stop : Nat := as.size) : m β
--|   Folds a monadic function over a list from the left, accumulating a value starting with `init`.
--|   The accumulated value is combined with the each element of the list in order, using `f`.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be folded.
--|   Folding proceeds from `start` (inclusive) to `stop` (exclusive), so no folding occurs unless
--|   `start < stop`. By default, the entire array is folded.
--|
--|   …
-- skip: monadic

--| def Array.foldlM.loop.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : β → α → m β) (as : Array α) (stop : Nat) (h : stop ≤ as.size) (i j : Nat)
--|    (b : β) : m β
-- skip: monadic

--| def Array.foldrMUnsafe.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → β → m β) (init : β) (as : Array α) (start : Nat := as.size)
--|    (stop : Nat := 0) : m β
--|   See comment at `forIn'Unsafe`
-- skip: monadic

--| def Array.foldrM.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → β → m β) (init : β) (as : Array α) (start : Nat := as.size)
--|    (stop : Nat := 0) : m β
--|   Folds a monadic function over an array from the right, accumulating a value starting with
--|   `init`. The accumulated value is combined with the each element of the list in reverse order,
--|   using `f`.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be folded.
--|   Folding proceeds from `start` (exclusive) to `stop` (inclusive), so no folding occurs unless
--|   `start > stop`. By default, the entire array is folded.
--|   …
-- skip: monadic

--| def Array.foldrM.fold.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → β → m β) (as : Array α) (stop i : Nat) (h : i ≤ as.size) (b : β) : m β
-- skip: monadic

--| def Array.mapMUnsafe.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → m β) (as : Array α) : m (Array β)
--|   See comment at `forIn'Unsafe`
-- skip: monadic

--| def Array.mapM.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → m β) (as : Array α) : m (Array β)
--|   Applies the monadic action `f` to every element in the array, left-to-right, and returns the
--|   array of results.
-- skip: monadic

--| def Array.mapM.map.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → m β) (as : Array α) (i : Nat) (bs : Array β) : m (Array β)
-- skip: monadic

--| def Array.mapFinIdxMUnsafe.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w}
--|    [Monad m] (as : Array α) (f : (i : Nat) → α → i < as.size → m β) : m (Array β)
--|   See comment at `forIn'Unsafe`. This mirrors `mapMUnsafe`, threading the index `i` and
--|   supplying the in-bounds proof via `lcProof`.
-- skip: monadic

--| def Array.mapFinIdxM.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (as : Array α) (f : (i : Nat) → α → i < as.size → m β) : m (Array β)
--|   Applies the monadic action `f` to every element in the array, along with the element's index
--|   and a proof that the index is in bounds, from left to right. Returns the array of results.
-- skip: monadic

--| def Array.mapFinIdxM.map.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w}
--|    [Monad m] (as : Array α) (f : (i : Nat) → α → i < as.size → m β) (i j : Nat)
--|    (inv : i + j = as.size) (bs : Array β) : m (Array β)
-- skip: monadic

--| def Array.mapIdxM.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : Nat → α → m β) (as : Array α) : m (Array β)
--|   Applies the monadic action `f` to every element in the array, along with the element's index,
--|   from left to right. Returns the array of results.
-- skip: monadic

--| def Array.firstM.{u, v, w} {β : Type v} {α : Type u} {m : Type v → Type w} [Alternative m]
--|    (f : α → m β) (as : Array α) : m β
--|   Maps `f` over the array and collects the results with `<|>`. The result for the end of the
--|   array is `failure`.
--|
--|   Examples:
--|   * `#[[], [1, 2], [], [2]].firstM List.head? = some 1`
--|   * `#[[], [], []].firstM List.head? = none`
--|   * `#[].firstM List.head? = none`
-- skip: monadic

--| def Array.findSomeM?.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → m (Option β)) (as : Array α) : m (Option β)
--|   Returns the first non-`none` result of applying the monadic function `f` to each element of
--|   the array, in order. Returns `none` if `f` returns `none` for all elements.
--|
--|   Example:
--|   ```lean example
--|   #eval #[7, 6, 5, 8, 1, 2, 6].findSomeM? fun i => do
--|     if i < 5 then
--|   …
-- skip: monadic

--| def Array.findM?.{u_1} {m : Type → Type u_1} {α : Type} [Monad m] (p : α → m Bool)
--|    (as : Array α) : m (Option α)
--|   Returns the first element of the array for which the monadic predicate `p` returns `true`, or
--|   `none` if no such element is found. Elements of the array are checked in order.
--|
--|   The monad `m` is restricted to `Type → Type` to avoid needing to use `ULift Bool` in `p`'s
--|   type.
--|
--|   Example:
--|   …
-- skip: monadic

--| def Array.findIdxM?.{u, u_1} {α : Type u} {m : Type → Type u_1} [Monad m] (p : α → m Bool)
--|    (as : Array α) : m (Option Nat)
--|   Finds the index of the first element of an array for which the monadic predicate `p` returns
--|   `true`. Elements are examined in order from left to right, and the search is terminated when
--|   an element that satisfies `p` is found. If no such element exists in the array, then `none` is
--|   returned.
-- skip: monadic

--| def Array.anyMUnsafe.{u, w} {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m Bool
-- skip: monadic

--| def Array.anyM.{u, w} {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m Bool
--|   Returns `true` if the monadic predicate `p` returns `true` for any element of `as`.
--|
--|   Short-circuits upon encountering the first `true`. The elements in `as` are examined in order
--|   from left to right.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be checked. Only
--|   the elements with indices from `start` (inclusive) to `stop` (exclusive) are checked. By
--|   default, the entire array is checked.
-- skip: monadic

--| def Array.anyM.loop.{u, w} {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Array α) (stop : Nat) (h : stop ≤ as.size) (j : Nat) : m Bool
-- skip: monadic

--| def Array.allM.{u, w} {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m Bool
--|   Returns `true` if the monadic predicate `p` returns `true` for every element of `as`.
--|
--|   Short-circuits upon encountering the first `false`. The elements in `as` are examined in order
--|   from left to right.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be checked. Only
--|   the elements with indices from `start` (inclusive) to `stop` (exclusive) are checked. By
--|   default, the entire array is checked.
-- skip: monadic

--| def Array.findSomeRevM?.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w}
--|    [Monad m] (f : α → m (Option β)) (as : Array α) : m (Option β)
--|   Returns the first non-`none` result of applying the monadic function `f` to each element of
--|   the array in reverse order, from right to left. Once a non-`none` result is found, no further
--|   elements are checked. Returns `none` if `f` returns `none` for all elements of the array.
--|
--|   Examples:
--|   ```lean example
--|   #eval #[1, 2, 0, -4, 1].findSomeRevM? (m := Except String) fun x => do
--|   …
-- skip: monadic

--| def Array.findRevM?.{w} {α : Type} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Array α) : m (Option α)
--|   Returns the last element of the array for which the monadic predicate `p` returns `true`, or
--|   `none` if no such element is found. Elements of the array are checked in reverse, from right
--|   to left..
--|
--|   The monad `m` is restricted to `Type → Type` to avoid needing to use `ULift Bool` in `p`'s
--|   type.
--|
--|   …
-- skip: monadic

--| def Array.forM.{u, v, w} {α : Type u} {m : Type v → Type w} [Monad m] (f : α → m PUnit)
--|    (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m PUnit
--|   Applies the monadic action `f` to each element of an array, in order.
--|
--|   The optional parameters `start` and `stop` control the region of the array to which `f` should
--|   be applied. Iteration proceeds from `start` (inclusive) to `stop` (exclusive), so `f` is not
--|   invoked unless `start < stop`. By default, the entire array is used.
-- skip: monadic

--| instance Array.instForMOfMonad.{u, u_1, u_2} {α : Type u} {m : Type u_1 → Type u_2} [Monad m] :
--|    ForM m (Array α) α

--| def Array.forRevM.{u, v, w} {α : Type u} {m : Type v → Type w} [Monad m] (f : α → m PUnit)
--|    (as : Array α) (start : Nat := as.size) (stop : Nat := 0) : m PUnit
--|   Applies the monadic action `f` to each element of an array from right to left, in reverse
--|   order.
--|
--|   The optional parameters `start` and `stop` control the region of the array to which `f` should
--|   be applied. Iteration proceeds from `start` (exclusive) to `stop` (inclusive), so no `f` is
--|   not invoked unless `start > stop`. By default, the entire array is used.
-- skip: monadic

--| def Array.foldl.{u, v} {α : Type u} {β : Type v} (f : β → α → β) (init : β) (as : Array α)
--|    (start : Nat := 0) (stop : Nat := as.size) : β
--|   Folds a function over an array from the left, accumulating a value starting with `init`. The
--|   accumulated value is combined with the each element of the array in order, using `f`.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be folded.
--|   Folding proceeds from `start` (inclusive) to `stop` (exclusive), so no folding occurs unless
--|   `start < stop`. By default, the entire array is used.
--|
--|   …
-- total

--| def Array.foldr.{u, v} {α : Type u} {β : Type v} (f : α → β → β) (init : β) (as : Array α)
--|    (start : Nat := as.size) (stop : Nat := 0) : β
--|   Folds a function over an array from the right, accumulating a value starting with `init`. The
--|   accumulated value is combined with the each element of the array in reverse order, using `f`.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be folded.
--|   Folding proceeds from `start` (exclusive) to `stop` (inclusive), so no folding occurs unless
--|   `start > stop`. By default, the entire array is used.
--|
--|   …
-- total

--| def Array.sum.{u_1} {α : Type u_1} [Add α] [Zero α] : Array α → α
--|   Computes the sum of the elements of an array.
--|
--|   Examples:
--|   * `#[a, b, c].sum = a + (b + (c + 0))`
--|   * `#[1, 2, 5].sum = 8`
-- total

--| def Array.prod.{u_1} {α : Type u_1} [Mul α] [One α] : Array α → α
--|   Computes the product of the elements of an array.
--|
--|   Examples:
--|   * `#[a, b, c].prod = a * (b * (c * 1))`
--|   * `#[1, 2, 5].prod = 10`
-- total

--| def Array.countP.{u} {α : Type u} (p : α → Bool) (as : Array α) : Nat
--|   Counts the number of elements in the array `as` that satisfy the Boolean predicate `p`.
--|
--|   Examples:
--|   * `#[1, 2, 3, 4, 5].countP (· % 2 == 0) = 2`
--|   * `#[1, 2, 3, 4, 5].countP (· < 5) = 4`
--|   * `#[1, 2, 3, 4, 5].countP (· > 5) = 0`
-- total

--| def Array.count.{u} {α : Type u} [BEq α] (a : α) (as : Array α) : Nat
--|   Counts the number of times an element occurs in an array.
--|
--|   Examples:
--|   * `#[1, 1, 2, 3, 5].count 1 = 2`
--|   * `#[1, 1, 2, 3, 5].count 5 = 1`
--|   * `#[1, 1, 2, 3, 5].count 4 = 0`
-- total

--| def Array.map.{u, v} {α : Type u} {β : Type v} (f : α → β) (as : Array α) : Array β
--|   Applies a function to each element of the array, returning the resulting array of values.
--|
--|   Examples:
--|   * `#[a, b, c].map f = #[f a, f b, f c]`
--|   * `#[].map Nat.succ = #[]`
--|   * `#["one", "two", "three"].map (·.length) = #[3, 3, 5]`
--|   * `#["one", "two", "three"].map (·.reverse) = #["eno", "owt", "eerht"]`
-- total

--| instance Array.instFunctor.{u_1} : Functor Array

--| def Array.mapFinIdx.{u, v} {α : Type u} {β : Type v} (as : Array α)
--|    (f : (i : Nat) → α → i < as.size → β) : Array β
--|   Applies a function to each element of the array along with the index at which that element is
--|   found, returning the array of results. In addition to the index, the function is also provided
--|   with a proof that the index is valid.
--|
--|   `Array.mapIdx` is a variant that does not provide the function with evidence that the index is
--|   valid.
-- total

--| def Array.mapIdx.{u, v} {α : Type u} {β : Type v} (f : Nat → α → β) (as : Array α) :
--|    Array β
--|   Applies a function to each element of the array along with the index at which that element is
--|   found, returning the array of results.
--|
--|   `Array.mapFinIdx` is a variant that additionally provides the function with a proof that the
--|   index is valid.
-- total

--| def Array.zipIdx.{u} {α : Type u} (xs : Array α) (start : Nat := 0) : Array (α × Nat)
--|   Pairs each element of an array with its index, optionally starting from an index other than
--|   `0`.
--|
--|   Examples:
--|   * `#[a, b, c].zipIdx = #[(a, 0), (b, 1), (c, 2)]`
--|   * `#[a, b, c].zipIdx 5 = #[(a, 5), (b, 6), (c, 7)]`
-- total

--| def Array.find?.{u} {α : Type u} (p : α → Bool) (as : Array α) : Option α
--|   Returns the first element of the array for which the predicate `p` returns `true`, or `none`
--|   if no such element is found.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].find? (· < 5) = some 1`
--|   * `#[7, 6, 5, 8, 1, 2, 6].find? (· < 1) = none`
-- total

--| def Array.findSome?.{u, v} {α : Type u} {β : Type v} (f : α → Option β) (as : Array α) :
--|    Option β
--|   Returns the first non-`none` result of applying the function `f` to each element of the array,
--|   in order. Returns `none` if `f` returns `none` for all elements.
--|
--|   Example:
--|   ```lean example
--|   #eval #[7, 6, 5, 8, 1, 2, 6].findSome? fun i =>
--|     if i < 5 then
--|   …
-- total

--| def Array.findSome!.{u, v} {α : Type u} {β : Type v} [Inhabited β] (f : α → Option β)
--|    (xs : Array α) : β
--|   Returns the first non-`none` result of applying the function `f` to each element of the array,
--|   in order. Panics if `f` returns `none` for all elements.
--|
--|   Example:
--|   ```lean example
--|   #eval #[7, 6, 5, 8, 1, 2, 6].findSome? fun i =>
--|     if i < 5 then
--|   …
-- Panics (value `default`) if `f` returns `none` everywhere.
declare_well_defined {α β : Type _} [Inhabited β] (f : α → Option β) (xs : Array α) :
    xs.findSome! f if xs.findSome? f ≠ none

--| def Array.findSomeRev?.{u, v} {α : Type u} {β : Type v} (f : α → Option β)
--|    (as : Array α) : Option β
--|   Returns the first non-`none` result of applying `f` to each element of the array in reverse
--|   order, from right to left. Returns `none` if `f` returns `none` for all elements of the array.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].findSome? (fun x => if x < 5 then some (10 * x) else none) = some
--|   10`
--|   * `#[7, 6, 5, 8, 1, 2, 6].findSome? (fun x => if x < 1 then some (10 * x) else none) = none`
-- total

--| def Array.findRev? {α : Type} (p : α → Bool) (as : Array α) : Option α
--|   Returns the last element of the array for which the predicate `p` returns `true`, or `none` if
--|   no such element is found.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].findRev? (· < 5) = some 2`
--|   * `#[7, 6, 5, 8, 1, 2, 6].findRev? (· < 1) = none`
-- total

--| def Array.findIdx?.{u} {α : Type u} (p : α → Bool) (as : Array α) : Option Nat
--|   Returns the index of the first element for which `p` returns `true`, or `none` if there is no
--|   such element.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].findIdx (· < 5) = some 4`
--|   * `#[7, 6, 5, 8, 1, 2, 6].findIdx (· < 1) = none`
-- total

--| def Array.findIdx?.loop.{u} {α : Type u} (p : α → Bool) (as : Array α) (j : Nat) :
--|    Option Nat
-- total

--| def Array.findFinIdx?.{u} {α : Type u} (p : α → Bool) (as : Array α) :
--|    Option (Fin as.size)
--|   Returns the index of the first element for which `p` returns `true`, or `none` if there is no
--|   such element. The index is returned as a `Fin`, which guarantees that it is in bounds.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].findFinIdx? (· < 5) = some (4 : Fin 7)`
--|   * `#[7, 6, 5, 8, 1, 2, 6].findFinIdx? (· < 1) = none`
-- total

--| def Array.findIdx.{u} {α : Type u} (p : α → Bool) (as : Array α) : Nat
--|   Returns the index of the first element for which `p` returns `true`, or the size of the array
--|   if there is no such element.
--|
--|   Examples:
--|   * `#[7, 6, 5, 8, 1, 2, 6].findIdx (· < 5) = 4`
--|   * `#[7, 6, 5, 8, 1, 2, 6].findIdx (· < 1) = 7`
-- `as.size` if no element satisfies `p`.
declare_well_defined {α : Type _} (p : α → Bool) (as : Array α) : as.findIdx p if
    as.any p

--| def Array.idxOfAux.{u} {α : Type u} [BEq α] (xs : Array α) (v : α) (i : Nat) :
--|    Option (Fin xs.size)
-- total

--| def Array.finIdxOf?.{u} {α : Type u} [BEq α] (xs : Array α) (v : α) : Option (Fin xs.size)
--|   Returns the index of the first element equal to `a`, or `none` if no element is equal to `a`.
--|   The index is returned as a `Fin`, which guarantees that it is in bounds.
--|
--|   Examples:
--|   * `#["carrot", "potato", "broccoli"].finIdxOf? "carrot" = some 0`
--|   * `#["carrot", "potato", "broccoli"].finIdxOf? "broccoli" = some 2`
--|   * `#["carrot", "potato", "broccoli"].finIdxOf? "tomato" = none`
--|   * `#["carrot", "potato", "broccoli"].finIdxOf? "anything else" = none`
-- total

--| def Array.idxOf.{u} {α : Type u} [BEq α] (a : α) : Array α → Nat
--|   Returns the index of the first element equal to `a`, or the size of the array if no element is
--|   equal to `a`.
--|
--|   Examples:
--|   * `#["carrot", "potato", "broccoli"].idxOf "carrot" = 0`
--|   * `#["carrot", "potato", "broccoli"].idxOf "broccoli" = 2`
--|   * `#["carrot", "potato", "broccoli"].idxOf "tomato" = 3`
--|   * `#["carrot", "potato", "broccoli"].idxOf "anything else" = 3`
-- `as.size` if `a` does not occur.
-- The body tests `x == a`, `contains` tests `a == x`: they agree only for a symmetric `BEq`.
declare_well_defined {α : Type _} [BEq α] (a : α) (as : Array α) : as.idxOf a if
    as.any (· == a)

--| def Array.idxOf?.{u} {α : Type u} [BEq α] (xs : Array α) (v : α) : Option Nat
--|   Returns the index of the first element equal to `a`, or `none` if no element is equal to `a`.
--|
--|   Examples:
--|   * `#["carrot", "potato", "broccoli"].idxOf? "carrot" = some 0`
--|   * `#["carrot", "potato", "broccoli"].idxOf? "broccoli" = some 2`
--|   * `#["carrot", "potato", "broccoli"].idxOf? "tomato" = none`
--|   * `#["carrot", "potato", "broccoli"].idxOf? "anything else" = none`
-- total

--| def Array.any.{u} {α : Type u} (as : Array α) (p : α → Bool) (start : Nat := 0)
--|    (stop : Nat := as.size) : Bool
--|   Returns `true` if `p` returns `true` for any element of `as`.
--|
--|   Short-circuits upon encountering the first `true`.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be checked. Only
--|   the elements with indices from `start` (inclusive) to `stop` (exclusive) are checked. By
--|   default, the entire array is checked.
--|   …
-- total

--| def Array.all.{u} {α : Type u} (as : Array α) (p : α → Bool) (start : Nat := 0)
--|    (stop : Nat := as.size) : Bool
--|   Returns `true` if `p` returns `true` for every element of `as`.
--|
--|   Short-circuits upon encountering the first `false`.
--|
--|   The optional parameters `start` and `stop` control the region of the array to be checked. Only
--|   the elements with indices from `start` (inclusive) to `stop` (exclusive) are checked. By
--|   default, the entire array is checked.
--|   …
-- total

--| def Array.contains.{u} {α : Type u} [BEq α] (as : Array α) (a : α) : Bool
--|   Checks whether `a` is an element of `as`, using `==` to compare elements.
--|
--|   `Array.elem` is a synonym that takes the element before the array.
--|
--|   Examples:
--|   * `#[1, 4, 2, 3, 3, 7].contains 3 = true`
--|   * `Array.contains #[1, 4, 2, 3, 3, 7] 5 = false`
-- total

--| def Array.elem.{u} {α : Type u} [BEq α] (a : α) (as : Array α) : Bool
--|   Checks whether `a` is an element of `as`, using `==` to compare elements.
--|
--|   `Array.contains` is a synonym that takes the array before the element.
--|
--|   For verification purposes, `Array.elem` is simplified to `Array.contains`.
--|
--|   Example:
--|   …
-- total

--| def Array.toListImpl.{u} {α : Type u} (as : Array α) : List α
--|   Convert a `Array α` into an `List α`. This is O(n) in the size of the array.
-- total

--| def Array.toListAppend.{u} {α : Type u} (as : Array α) (l : List α) : List α
--|   Prepends an array to a list. The elements of the array are at the beginning of the resulting
--|   list.
--|
--|   Equivalent to `as.toList ++ l`.
--|
--|   Examples:
--|   * `#[1, 2].toListAppend [3, 4] = [1, 2, 3, 4]`
--|   …
-- total

--| def Array.append.{u} {α : Type u} (as bs : Array α) : Array α
--|   Appends two arrays. Normally used via the `++` operator.
--|
--|   Appending arrays takes time proportional to the length of the second array.
--|
--|   Examples:
--|   * `#[1, 2, 3] ++ #[4, 5] = #[1, 2, 3, 4, 5]`.
--|   * `#[] ++ #[4, 5] = #[4, 5]`.
--|   * `#[1, 2, 3] ++ #[] = #[1, 2, 3]`.
-- total

--| instance Array.instAppend.{u} {α : Type u} : Append (Array α)

--| def Array.appendList.{u} {α : Type u} (as : Array α) (bs : List α) : Array α
--|   Appends an array and a list.
--|
--|   Takes time proportional to the length of the list..
--|
--|   Examples:
--|   * `#[1, 2, 3].appendList [4, 5] = #[1, 2, 3, 4, 5]`.
--|   * `#[].appendList [4, 5] = #[4, 5]`.
--|   * `#[1, 2, 3].appendList [] = #[1, 2, 3]`.
-- total

--| instance Array.instHAppendList.{u} {α : Type u} : HAppend (Array α) (List α) (Array α)

--| def Array.flatMapM.{u, u_1, u_2} {α : Type u} {m : Type u_1 → Type u_2} {β : Type u_1}
--|    [Monad m] (f : α → m (Array β)) (as : Array α) : m (Array β)
--|   Applies a monadic function that returns an array to each element of an array, from left to
--|   right. The resulting arrays are appended.
-- skip: monadic

--| def Array.flatMap.{u, u_1} {α : Type u} {β : Type u_1} (f : α → Array β) (as : Array α) :
--|    Array β
--|   Applies a function that returns an array to each element of an array. The resulting arrays are
--|   appended.
--|
--|   Examples:
--|   * `#[2, 3, 2].flatMap Array.range = #[0, 1, 0, 1, 2, 0, 1]`
--|   * `#[['a', 'b'], ['c', 'd', 'e']].flatMap List.toArray = #['a', 'b', 'c', 'd', 'e']`
-- total

--| def Array.flatten.{u} {α : Type u} (xss : Array (Array α)) : Array α
--|   Appends the contents of array of arrays into a single array. The resulting array contains the
--|   same elements as the nested arrays in the same order.
--|
--|   Examples:
--|   * `#[#[5], #[4], #[3, 2]].flatten = #[5, 4, 3, 2]`
--|   * `#[#[0, 1], #[], #[2], #[1, 0, 1]].flatten = #[0, 1, 2, 1, 0, 1]`
--|   * `(#[] : Array Nat).flatten = #[]`
-- total

--| def Array.reverse.{u} {α : Type u} (as : Array α) : Array α
--|   Reverses an array by repeatedly swapping elements.
--|
--|   The original array is modified in place if there are no other references to it.
--|
--|   Examples:
--|   * `(#[] : Array Nat).reverse = #[]`
--|   * `#[0, 1].reverse = #[1, 0]`
--|   * `#[0, 1, 2].reverse = #[2, 1, 0]`
-- total

--| def Array.reverse.loop.{u} {α : Type u} (as : Array α) (i : Nat) (j : Fin as.size) :
--|    Array α
-- total

--| def Array.filter.{u} {α : Type u} (p : α → Bool) (as : Array α) (start : Nat := 0)
--|    (stop : Nat := as.size) : Array α
--|   Returns the array of elements in `as` for which `p` returns `true`.
--|
--|   Only elements from `start` (inclusive) to `stop` (exclusive) are considered. Elements outside
--|   that range are discarded. By default, the entire array is considered.
--|
--|   Examples:
--|   * `#[1, 2, 5, 2, 7, 7].filter (· > 2) = #[5, 7, 7]`
--|   …
-- total

--| def Array.filterM.{u_1} {m : Type → Type u_1} {α : Type} [Monad m] (p : α → m Bool)
--|    (as : Array α) (start : Nat := 0) (stop : Nat := as.size) : m (Array α)
--|   Applies the monadic predicate `p` to every element in the array, in order from left to right,
--|   and returns the array of elements for which `p` returns `true`.
--|
--|   Only elements from `start` (inclusive) to `stop` (exclusive) are considered. Elements outside
--|   that range are discarded. By default, the entire array is checked.
--|
--|   Example:
--|   …
-- skip: monadic

--| def Array.filterRevM.{u_1} {m : Type → Type u_1} {α : Type} [Monad m] (p : α → m Bool)
--|    (as : Array α) (start : Nat := as.size) (stop : Nat := 0) : m (Array α)
--|   Applies the monadic predicate `p` on every element in the array in reverse order, from right
--|   to left, and returns those elements for which `p` returns `true`. The elements of the returned
--|   list are in the same order as in the input list.
--|
--|   Only elements from `start` (exclusive) to `stop` (inclusive) are considered. Elements outside
--|   that range are discarded. Because the array is examined in reverse order, elements are only
--|   examined when `start > stop`. By default, the entire array is considered.
--|   …
-- skip: monadic

--| def Array.filterMapM.{u, u_1, u_2} {α : Type u} {m : Type u_1 → Type u_2} {β : Type u_1}
--|    [Monad m] (f : α → m (Option β)) (as : Array α) (start : Nat := 0)
--|    (stop : Nat := as.size) : m (Array β)
--|   Applies a monadic function that returns an `Option` to each element of an array, collecting
--|   the non-`none` values.
--|
--|   Only elements from `start` (inclusive) to `stop` (exclusive) are considered. Elements outside
--|   that range are discarded. By default, the entire array is considered.
--|
--|   Example:
--|   …
-- skip: monadic

--| def Array.filterMap.{u, u_1} {α : Type u} {β : Type u_1} (f : α → Option β) (as : Array α)
--|    (start : Nat := 0) (stop : Nat := as.size) : Array β
--|   Applies a function that returns an `Option` to each element of an array, collecting the
--|   non-`none` values.
--|
--|   Example:
--|   ```lean example
--|   #eval #[1, 2, 5, 2, 7, 7].filterMap fun x =>
--|     if x > 2 then some (2 * x) else none
--|   …
-- total

--| def Array.getMax?.{u} {α : Type u} (as : Array α) (lt : α → α → Bool) : Option α
--|   Returns the largest element of the array, as determined by the comparison `lt`, or `none` if
--|   the array is empty.
--|
--|   Examples:
--|   * `(#[] : Array Nat).getMax? (· < ·) = none`
--|   * `#["red", "green", "blue"].getMax? (·.length < ·.length) = some "green"`
--|   * `#["red", "green", "blue"].getMax? (· < ·) = some "red"`
-- total

--| def Array.partition.{u} {α : Type u} (p : α → Bool) (as : Array α) : Array α × Array α
--|   Returns a pair of arrays that together contain all the elements of `as`. The first array
--|   contains those elements for which `p` returns `true`, and the second contains those for which
--|   `p` returns `false`.
--|
--|   `as.partition p` is equivalent to `(as.filter p, as.filter (not ∘ p))`, but it is more
--|   efficient since it only has to do one pass over the array.
--|
--|   …
-- total

--| def Array.popWhile.{u} {α : Type u} (p : α → Bool) (as : Array α) : Array α
--|   Removes all the elements that satisfy a predicate from the end of an array.
--|
--|   The longest contiguous sequence of elements that all satisfy the predicate is removed.
--|
--|   Examples:
--|   * `#[0, 1, 2, 3, 4].popWhile (· > 2) = #[0, 1, 2]`
--|   * `#[3, 2, 3, 4].popWhile (· > 2) = #[3, 2]`
--|   * `(#[] : Array Nat).popWhile (· > 2) = #[]`
-- total

--| def Array.takeWhile.{u} {α : Type u} (p : α → Bool) (as : Array α) : Array α
--|   Returns a new array that contains the longest prefix of elements that satisfy the predicate
--|   `p` from an array.
--|
--|   Examples:
--|   * `#[0, 1, 2, 3, 2, 1].takeWhile (· < 2) = #[0, 1]`
--|   * `#[0, 1, 2, 3, 2, 1].takeWhile (· < 20) = #[0, 1, 2, 3, 2, 1]`
--|   * `#[0, 1, 2, 3, 2, 1].takeWhile (· < 0) = #[]`
-- total

--| def Array.eraseIdx.{u} {α : Type u} (xs : Array α) (i : Nat)
--|    (h : i < xs.size := by get_elem_tactic) : Array α
--|   Removes the element at a given index from an array without a run-time bounds check.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all elements at positions
--|   greater than `i`.
--|
--|   Examples:
--|   * `#["apple", "pear", "orange"].eraseIdx 0 = #["pear", "orange"]`
--|   …
-- total

--| def Array.eraseIdxIfInBounds.{u} {α : Type u} (xs : Array α) (i : Nat) : Array α
--|   Removes the element at a given index from an array. Does nothing if the index is out of
--|   bounds.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all elements at positions
--|   greater than `i`.
--|
--|   Examples:
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) :
    xs.eraseIdxIfInBounds i if i < xs.size

--| def Array.eraseIdx!.{u} {α : Type u} (xs : Array α) (i : Nat) : Array α
--|   Removes the element at a given index from an array. Panics if the index is out of bounds.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all elements at positions
--|   greater than `i`.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} (xs : Array α) (i : Nat) : xs.eraseIdx! i if
    i < xs.size

--| def Array.erase.{u} {α : Type u} [BEq α] (as : Array α) (a : α) : Array α
--|   Removes the first occurrence of a specified element from an array, or does nothing if it is
--|   not present.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all later elements.
--|
--|   Examples:
--|   * `#[1, 2, 3].erase 2 = #[1, 3]`
--|   …
-- total

--| def Array.eraseP.{u} {α : Type u} (as : Array α) (p : α → Bool) : Array α
--|   Removes the first element that satisfies the predicate `p`. If no element satisfies `p`, the
--|   array is returned unmodified.
--|
--|   This function takes worst-case `O(n)` time because it back-shifts all later elements.
--|
--|   Examples:
--|   * `#["red", "green", "", "blue"].eraseP (·.isEmpty) = #["red", "green", "blue"]`
--|   …
-- total

--| def Array.insertIdx.{u} {α : Type u} (as : Array α) (i : Nat) (a : α) :
--|    autoParam (i ≤ as.size) Array.insertIdx._auto_1 → Array α
--|   Inserts an element into an array at the specified index. If the index is greater than the size
--|   of the array, then the array is returned unmodified.
--|
--|   In other words, the new element is inserted into the array `as` after the first `i` elements
--|   of `as`.
--|
--|   This function takes worst case `O(n)` time because it has to swap the inserted element into
--|   …
-- total

--| def Array.insertIdx!.{u} {α : Type u} (as : Array α) (i : Nat) (a : α) : Array α
--|   Inserts an element into an array at the specified index. Panics if the index is greater than
--|   the size of the array.
--|
--|   In other words, the new element is inserted into the array `as` after the first `i` elements
--|   of `as`.
--|
--|   This function takes worst case `O(n)` time because it has to swap the inserted element into
--|   …
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} (as : Array α) (i : Nat) (a : α) :
    as.insertIdx! i a if i ≤ as.size

--| def Array.insertIdxIfInBounds.{u} {α : Type u} (as : Array α) (i : Nat) (a : α) : Array α
--|   Inserts an element into an array at the specified index. The array is returned unmodified if
--|   the index is greater than the size of the array.
--|
--|   In other words, the new element is inserted into the array `as` after the first `i` elements
--|   of `as`.
--|
--|   This function takes worst case `O(n)` time because it has to swap the inserted element into
--|   …
-- Questionable: an out-of-bounds index documentedly leaves the array unchanged.
declare_well_defined {α : Type _} (as : Array α) (i : Nat) (a : α) :
    as.insertIdxIfInBounds i a if i ≤ as.size

--| def Array.isPrefixOfAux.{u} {α : Type u} [BEq α] (as bs : Array α)
--|    (hle : as.size ≤ bs.size) (i : Nat) : Bool
-- total

--| def Array.isPrefixOf.{u} {α : Type u} [BEq α] (as bs : Array α) : Bool
--|   Return `true` if `as` is a prefix of `bs`, or `false` otherwise.
--|
--|   Examples:
--|   * `#[0, 1, 2].isPrefixOf #[0, 1, 2, 3] = true`
--|   * `#[0, 1, 2].isPrefixOf #[0, 1, 2] = true`
--|   * `#[0, 1, 2].isPrefixOf #[0, 1] = false`
--|   * `#[].isPrefixOf #[0, 1] = true`
-- total

--| def Array.zipWithMAux.{u, v, w, u_1} {α : Type u} {β : Type u_1} {γ : Type v}
--|    {m : Type v → Type w} [Monad m] (as : Array α) (bs : Array β) (f : α → β → m γ)
--|    (i : Nat) (cs : Array γ) : m (Array γ)
-- skip: monadic

--| def Array.zipWith.{u, u_1, u_2} {α : Type u} {β : Type u_1} {γ : Type u_2} (f : α → β → γ)
--|    (as : Array α) (bs : Array β) : Array γ
--|   Applies a function to the corresponding elements of two arrays, stopping at the end of the
--|   shorter array.
--|
--|   Examples:
--|   * `#[1, 2].zipWith (· + ·) #[5, 6] = #[6, 8]`
--|   * `#[1, 2, 3].zipWith (· + ·) #[5, 6, 10] = #[6, 8, 13]`
--|   * `#[].zipWith (· + ·) #[5, 6] = #[]`
--|   * `#[x₁, x₂, x₃].zipWith f #[y₁, y₂, y₃, y₄] = #[f x₁ y₁, f x₂ y₂, f x₃ y₃]`
-- total

--| def Array.zip.{u, u_1} {α : Type u} {β : Type u_1} (as : Array α) (bs : Array β) :
--|    Array (α × β)
--|   Combines two arrays into an array of pairs in which the first and second components are the
--|   corresponding elements of each input array. The resulting array is the length of the shorter
--|   of the input arrays.
--|
--|   Examples:
--|   * `#["Mon", "Tue", "Wed"].zip #[1, 2, 3] = #[("Mon", 1), ("Tue", 2), ("Wed", 3)]`
--|   * `#["Mon", "Tue", "Wed"].zip #[1, 2] = #[("Mon", 1), ("Tue", 2)]`
--|   * `#[x₁, x₂, x₃].zip #[y₁, y₂, y₃, y₄] = #[(x₁, y₁), (x₂, y₂), (x₃, y₃)]`
-- total

--| def Array.zipWithAll.{u, u_1, u_2} {α : Type u} {β : Type u_1} {γ : Type u_2}
--|    (f : Option α → Option β → γ) (as : Array α) (bs : Array β) : Array γ
--|   Applies a function to the corresponding elements of both arrays, stopping when there are no
--|   more elements in either array. If one array is shorter than the other, the function is passed
--|   `none` for the missing elements.
--|
--|   Examples:
--|   * `#[1, 6].zipWithAll min #[5, 2] = #[some 1, some 2]`
--|   * `#[1, 2, 3].zipWithAll Prod.mk #[5, 6] = #[(some 1, some 5), (some 2, some 6), (some 3,
--|   …
-- total

--| def Array.zipWithM.{u, v, w, u_1} {α : Type u} {β : Type u_1} {γ : Type v}
--|    {m : Type v → Type w} [Monad m] (f : α → β → m γ) (as : Array α) (bs : Array β) :
--|    m (Array γ)
--|   Applies a monadic function to the corresponding elements of two arrays, left-to-right,
--|   stopping at the end of the shorter array. `zipWithM f as bs` is equivalent to `mapM id
--|   (zipWith f as bs)`.
-- skip: monadic

--| def Array.unzip.{u, u_1} {α : Type u} {β : Type u_1} (as : Array (α × β)) :
--|    Array α × Array β
--|   Separates an array of pairs into two arrays that contain the respective first and second
--|   components.
--|
--|   Examples:
--|   * `#[("Monday", 1), ("Tuesday", 2)].unzip = (#["Monday", "Tuesday"], #[1, 2])`
--|   * `#[(x₁, y₁), (x₂, y₂), (x₃, y₃)].unzip = (#[x₁, x₂, x₃], #[y₁, y₂, y₃])`
--|   * `(#[] : Array (Nat × String)).unzip = ((#[], #[]) : List Nat × List String)`
-- total

--| def Array.replace.{u} {α : Type u} [BEq α] (xs : Array α) (a b : α) : Array α
--|   Replaces the first occurrence of `a` with `b` in an array. The modification is performed in-
--|   place when the reference to the array is unique. Returns the array unmodified when `a` is not
--|   present.
--|
--|   Examples:
--|   * `#[1, 2, 3, 2, 1].replace 2 5 = #[1, 5, 3, 2, 1]`
--|   * `#[1, 2, 3, 2, 1].replace 0 5 = #[1, 2, 3, 2, 1]`
--|   * `#[].replace 2 5 = #[]`
-- total

--| instance Array.instLT.{u} {α : Type u} [LT α] : LT (Array α)

--| instance Array.instLE.{u} {α : Type u} [LT α] : LE (Array α)

--| def Array.leftpad.{u} {α : Type u} (n : Nat) (a : α) (xs : Array α) : Array α
--|   Pads `xs : Array α` on the left with repeated occurrences of `a : α` until it is of size `n`.
--|   If `xs` already has at least `n` elements, it is returned unmodified.
--|
--|   Examples:
--|   * `#[1, 2, 3].leftpad 5 0 = #[0, 0, 1, 2, 3]`
--|   * `#["red", "green", "blue"].leftpad 4 "blank" = #["blank", "red", "green", "blue"]`
--|   * `#["red", "green", "blue"].leftpad 3 "blank" = #["red", "green", "blue"]`
--|   * `#["red", "green", "blue"].leftpad 1 "blank" = #["red", "green", "blue"]`
-- total

--| def Array.rightpad.{u} {α : Type u} (n : Nat) (a : α) (xs : Array α) : Array α
--|   Pads `xs : Array α` on the right with repeated occurrences of `a : α` until it is of length
--|   `n`. If `l` already has at least `n` elements, it is returned unmodified.
--|
--|   Examples:
--|   * `#[1, 2, 3].rightpad 5 0 = #[1, 2, 3, 0, 0]`
--|   * `#["red", "green", "blue"].rightpad 4 "blank" = #["red", "green", "blue", "blank"]`
--|   * `#["red", "green", "blue"].rightpad 3 "blank" = #["red", "green", "blue"]`
--|   * `#["red", "green", "blue"].rightpad 1 "blank" = #["red", "green", "blue"]`
-- total

--| def Array.reduceOption.{u} {α : Type u} (as : Array (Option α)) : Array α
--|   Drop `none`s from a Array, and replace each remaining `some a` with `a`.
-- total

--| def Array.eraseReps.{u_1} {α : Type u_1} [BEq α] (as : Array α) : Array α
--|   Erases repeated elements, keeping the first element of each run.
--|
--|   `O(|as|)`.
--|
--|   Example:
--|   * `#[1, 3, 2, 2, 2, 3, 3, 5].eraseReps = #[1, 3, 2, 3, 5]`
-- total

--| def Array.allDiff.{u} {α : Type u} [BEq α] (as : Array α) : Bool
--|   Returns `true` if no two elements of `as` are equal according to the `==` operator.
--|
--|   Examples:
--|   * `#["red", "green", "blue"].allDiff = true`
--|   * `#["red", "green", "red"].allDiff = false`
--|   * `(#[] : Array Nat).allDiff = true`
-- total

--| def Array.getEvenElems.{u} {α : Type u} (as : Array α) : Array α
--|   Returns a new array that contains the elements at even indices in `as`, starting with the
--|   element at index `0`.
--|
--|   Examples:
--|   * `#[0, 1, 2, 3, 4].getEvenElems = #[0, 2, 4]`
--|   * `#[1, 2, 3, 4].getEvenElems = #[1, 3]`
--|   * `#["red", "green", "blue"].getEvenElems = #["red", "blue"]`
--|   * `(#[] : Array String).getEvenElems = #[]`
-- total

--| def Array.repr.{u} {α : Type u} [Repr α] (xs : Array α) : Std.Format
-- total

/-! ## Tags of operations not declared in this module -/
