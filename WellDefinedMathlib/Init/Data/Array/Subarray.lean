module

public import Init.Data.Array.Subarray
import all Init.Data.Array.Subarray
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.Array.Subarray`

Mirror of `Init.Data.Array.Subarray` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Array.Subarray`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev Subarray.{u} (α : Type u) : Type u
--|   A region of some underlying array.
--|
--|   A subarray contains an array together with the start and end indices of a region of interest.
--|   Subarrays can be used to avoid copying or allocating space, while being more convenient than
--|   tracking the bounds by hand. The region of interest consists of every index that is both
--|   greater than or equal to `start` and strictly less than `stop`.
-- total

--| def Subarray.array.{u_1} {α : Type u_1} (xs : Subarray α) : Array α
--|   The underlying array.
-- total

--| def Subarray.start.{u_1} {α : Type u_1} (xs : Subarray α) : Nat
--|   The starting index of the region of interest (inclusive).
-- total

--| def Subarray.stop.{u_1} {α : Type u_1} (xs : Subarray α) : Nat
--|   The ending index of the region of interest (exclusive).
-- total

--| instance Subarray.instSliceSizeSubarrayData.{u_1} {α : Type u_1} :
--|    Std.Slice.SliceSize (Std.Slice.Internal.SubarrayData α)

--| def Subarray.get.{u_1} {α : Type u_1} (s : Subarray α) (i : Fin (Std.Slice.size s)) : α
--|   Extracts an element from the subarray.
--|
--|   The index is relative to the start of the subarray, rather than the underlying array.
-- total

--| instance Subarray.instGetElemNatLtSizeSubarrayData.{u_1} {α : Type u_1} :
--|    GetElem (Subarray α) Nat α fun xs i ↦ i < Std.Slice.size xs

--| def Subarray.getD.{u_1} {α : Type u_1} (s : Subarray α) (i : Nat) (v₀ : α) : α
--|   Extracts an element from the subarray, or returns a default value `v₀` when the index is out
--|   of bounds.
--|
--|   The index is relative to the start and end of the subarray, rather than the underlying array.
-- total

--| abbrev Subarray.get!.{u_1} {α : Type u_1} [Inhabited α] (s : Subarray α) (i : Nat) : α
--|   Extracts an element from the subarray, or returns a default value when the index is out of
--|   bounds.
--|
--|   The index is relative to the start and end of the subarray, rather than the underlying array.
--|   The default value is that provided by the `Inhabited α` instance.
-- Returns `default` out of bounds.
declare_well_defined {α : Type _} [Inhabited α] (s : Subarray α) (i : Nat) : s.get! i if
    i < Std.Slice.size s

--| def Subarray.popFront.{u_1} {α : Type u_1} (s : Subarray α) : Subarray α
--|   Shrinks the subarray by incrementing its starting index if possible, returning it unchanged if
--|   not.
--|
--|   Examples:
--|   * `#[1,2,3].toSubarray.popFront.toArray = #[2, 3]`
--|   * `#[1,2,3].toSubarray.popFront.popFront.toArray = #[3]`
--|   * `#[1,2,3].toSubarray.popFront.popFront.popFront.toArray = #[]`
--|   * `#[1,2,3].toSubarray.popFront.popFront.popFront.popFront.toArray = #[]`
-- Questionable: an empty subarray is documentedly returned unchanged.
declare_well_defined {α : Type _} (s : Subarray α) : s.popFront if Std.Slice.size s ≠ 0

--| def Subarray.empty.{u_1} {α : Type u_1} : Subarray α
--|   The empty subarray.
--|
--|   This empty subarray is backed by an empty array.
-- total

--| instance Subarray.instEmptyCollection.{u_1} {α : Type u_1} : EmptyCollection (Subarray α)

--| def Subarray.foldrM.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (f : α → β → m β) (init : β) (as : Subarray α) : m β
--|   Folds a monadic operation from right to left over the elements in a subarray.
--|
--|   An accumulator of type `β` is constructed by starting with `init` and monadically combining
--|   each element of the subarray with the current accumulator value in turn, moving from the end
--|   to the start. The monad in question may permit early termination or repetition.
--|
--|   Examples:
--|   …
-- skip: monadic

--| def Subarray.anyM.{u, w} {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Subarray α) : m Bool
--|   Checks whether any of the elements in a subarray satisfy a monadic Boolean predicate.
--|
--|   The elements are tested starting at the lowest index and moving up. The search terminates as
--|   soon as an element that satisfies the predicate is found.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: monadic

--| def Subarray.allM.{u, w} {α : Type u} {m : Type → Type w} [Monad m] (p : α → m Bool)
--|    (as : Subarray α) : m Bool
--|   Checks whether all of the elements in a subarray satisfy a monadic Boolean predicate.
--|
--|   The elements are tested starting at the lowest index and moving up. The search terminates as
--|   soon as an element that does not satisfy the predicate is found.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: monadic

--| def Subarray.forM.{u, v, w} {α : Type u} {m : Type v → Type w} [Monad m] (f : α → m PUnit)
--|    (as : Subarray α) : m PUnit
--|   Runs a monadic action on each element of a subarray.
--|
--|   The elements are processed starting at the lowest index and moving up.
-- skip: monadic

--| def Subarray.forRevM.{u, v, w} {α : Type u} {m : Type v → Type w} [Monad m]
--|    (f : α → m PUnit) (as : Subarray α) : m PUnit
--|   Runs a monadic action on each element of a subarray, in reverse order.
--|
--|   The elements are processed starting at the highest index and moving down.
-- skip: monadic

--| def Subarray.foldr.{u, v} {α : Type u} {β : Type v} (f : α → β → β) (init : β)
--|    (as : Subarray α) : β
--|   Folds an operation from right to left over the elements in a subarray.
--|
--|   An accumulator of type `β` is constructed by starting with `init` and combining each element
--|   of the subarray with the current accumulator value in turn, moving from the end to the start.
--|
--|   Examples:
--|   * `#["red", "green", "blue"].toSubarray.foldr (·.length + ·) 0 = 12`
--|   * `#["red", "green", "blue"].toSubarray.popFront.foldr (·.length + ·) 0 = 9`
-- total

--| def Subarray.any.{u} {α : Type u} (p : α → Bool) (as : Subarray α) : Bool
--|   Checks whether any of the elements in a subarray satisfy a Boolean predicate.
--|
--|   The elements are tested starting at the lowest index and moving up. The search terminates as
--|   soon as an element that satisfies the predicate is found.
-- total

--| def Subarray.all.{u} {α : Type u} (p : α → Bool) (as : Subarray α) : Bool
--|   Checks whether all of the elements in a subarray satisfy a Boolean predicate.
--|
--|   The elements are tested starting at the lowest index and moving up. The search terminates as
--|   soon as an element that does not satisfy the predicate is found.
-- total

--| def Subarray.findSomeRevM?.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w}
--|    [Monad m] (as : Subarray α) (f : α → m (Option β)) : m (Option β)
--|   Applies a monadic function to each element in a subarray in reverse order, stopping at the
--|   first element for which the function succeeds by returning a value other than `none`. The
--|   succeeding value is returned, or `none` if there is no success.
--|
--|   Example:
--|   ```lean example
--|   #eval #["red", "green", "blue"].toSubarray.findSomeRevM? fun x => do
--|   …
-- skip: monadic

--| def Subarray.findRevM?.{w} {α : Type} {m : Type → Type w} [Monad m] (as : Subarray α)
--|    (p : α → m Bool) : m (Option α)
--|   Applies a monadic Boolean predicate to each element in a subarray in reverse order, stopping
--|   at the first element that satisfies the predicate. The element that satisfies the predicate is
--|   returned, or `none` if no element satisfies it.
--|
--|   Example:
--|   ```lean example
--|   #eval #["red", "green", "blue"].toSubarray.findRevM? fun x => do
--|   …
-- skip: monadic

--| def Subarray.findRev? {α : Type} (as : Subarray α) (p : α → Bool) : Option α
--|   Tests each element in a subarray with a Boolean predicate in reverse order, stopping at the
--|   first element that satisfies the predicate. The element that satisfies the predicate is
--|   returned, or `none` if no element satisfies the predicate.
--|
--|   Examples:
--|   * `#["red", "green", "blue"].toSubarray.findRev? (·.length ≠ 4) = some "green"`
--|   * `#["red", "green", "blue"].toSubarray.findRev? (fun _ => true) = some "blue"`
--|   * `#["red", "green", "blue"].toSubarray 0 0 |>.findRev? (fun _ => true) = none`
-- total

--| def Array.toSubarray.{u} {α : Type u} (as : Array α) (start : Nat := 0)
--|    (stop : Nat := as.size) : Subarray α
--|   Returns a subarray of an array, with the given bounds.
--|
--|   If `start` or `stop` are not valid bounds for a subarray, then they are clamped to array's
--|   size. Additionally, the starting index is clamped to the ending index.
-- Questionable: invalid bounds are documentedly clamped, as for `Array.extract`.
declare_well_defined {α : Type _} (as : Array α) (start stop : Nat) : as.toSubarray start stop if
    [start ≤ stop, stop ≤ as.size]

/-! ## Tags of operations not declared in this module -/
