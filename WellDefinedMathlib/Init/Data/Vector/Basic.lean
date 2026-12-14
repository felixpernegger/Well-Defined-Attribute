module

public import Init.Data.Vector.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Fin.Lemmas
public import WellDefinedMathlib.Init.Data.List.BasicAux
public import WellDefinedMathlib.Init.Data.Option.BasicAux

/-!
# Well-definedness tags for `Init.Data.Vector.Basic`

The tags that can first be stated in `Init.Data.Vector.Basic` (see `scripts/mirror.py`). The imports
and the `--|` lines (the signature and the docstring of the declaration tagged below them) are
generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Vector.back!.{u_1} {α : Type u_1} {n : Nat} [Inhabited α] (xs : Vector α n) : α
--|   The last element of a vector. Panics if the vector is empty.
-- Panics (value `default`) on the empty vector.
declare_well_defined {α : Type _} {n : Nat} [Inhabited α] (xs : Vector α n) : xs.back! if n ≠ 0

--| def Vector.pop.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : Vector α (n - 1)
--|   Remove the last element of a vector.
-- Questionable: on the empty vector this returns the empty vector.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) : xs.pop if n ≠ 0

--| def Vector.setIfInBounds.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat)
--|    (x : α) : Vector α n
--|   Set an element in a vector using a `Nat` index. Returns the vector unchanged if the index is
--|   out of bounds.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- Questionable: an out-of-bounds index documentedly leaves the vector unchanged.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
    xs.setIfInBounds i x if i < n

--| def Vector.set!.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
--|    Vector α n
--|   Set an element in a vector using a `Nat` index. Panics if the index is out of bounds.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
    xs.set! i x if i < n

--| def Vector.extract.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (start : Nat := 0)
--|    (stop : Nat := n) : Vector α (min stop n - start)
--|   Extracts the slice of a vector from indices `start` to `stop` (exclusive). If `start ≥ stop`,
--|   the result is empty. If `stop` is greater than the size of the vector, the size is used
--|   instead.
-- Questionable: `stop` is documentedly clamped, and `start ≥ stop` gives the empty vector.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (start stop : Nat) :
    xs.extract start stop if [start ≤ stop, stop ≤ n]

--| def Vector.swapIfInBounds.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i j : Nat) :
--|    Vector α n
--|   Swap two elements of a vector using `Nat` indices. Panics if either index is out of bounds.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- The docstring says it panics out of bounds (the name says it is a no-op).
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i j : Nat) :
    xs.swapIfInBounds i j if [i < n, j < n]

--| def Vector.swapAt!.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
--|    α × Vector α n
--|   Swaps an element of a vector with a given value using a `Nat` index. Panics if the index is
--|   out of bounds. The original value is returned along with the updated vector.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
    xs.swapAt! i x if i < n

--| def Vector.eraseIdx!.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) :
--|    Vector α (n - 1)
--|   Delete an element of a vector using a `Nat` index. Panics if the index is out of bounds.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) :
    xs.eraseIdx! i if i < n

--| def Vector.insertIdx!.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
--|    Vector α (n + 1)
--|   Insert an element into a vector using a `Nat` index. Panics if the index is out of bounds.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) :
    xs.insertIdx! i x if i ≤ n

--| def Vector.tail.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : Vector α (n - 1)
--|   Delete the first element of a vector. Returns the empty vector if the input vector is empty.
--|
--|   We immediately simplify this to the `extract` operation, so there is no verification API for
--|   this function.
-- Questionable: on the empty vector this documentedly returns the empty vector.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) : xs.tail if n ≠ 0

/-! ## Tags of operations not declared in this module -/
