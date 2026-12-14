module

public import Init.Data.Array.Subarray
import all Init.Data.Array.Subarray
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.Basic

/-!
# Well-definedness tags for `Init.Data.Array.Subarray`

The tags that can first be stated in `Init.Data.Array.Subarray` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
