module

public import Init.Prelude
public import WellDefined

/-!
# Well-definedness tags for `Init.Prelude`

The tags that can first be stated in `Init.Prelude` (see `scripts/mirror.py`). The imports and the
`--|` lines (the signature and the docstring of the declaration tagged below them) are generated;
everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Nat.pred : Nat → Nat
--|   The predecessor of a natural number is one less than it. The predecessor of `0` is defined to
--|   be `0`.
--|
--|   This definition is overridden in the compiler with an efficient implementation. This
--|   definition is the logical model.
-- Questionable: `Nat.pred 0 = 0` is documented, but `0` has no predecessor.
declare_well_defined (n : Nat) : Nat.pred n if 0 < n

--| def Nat.sub : Nat → Nat → Nat
--|   Subtraction of natural numbers, truncated at `0`. Usually used via the `-` operator.
--|
--|   If a result would be less than zero, then the result is zero.
--|
--|   This definition is overridden in both the kernel and the compiler to efficiently evaluate
--|   using the arbitrary-precision arithmetic library. The definition provided here is the logical
--|   model.
--|   …
-- Questionable: truncation at `0` is documented, but `a - b` for `a < b` is not the difference.
declare_well_defined (a b : Nat) : Nat.sub a b if b ≤ a

--| def Nat.modCore (x y : Nat) : Nat
--|   The modulo operator, which computes the remainder when dividing one natural number by another.
--|   Usually accessed via the `%` operator. When the divisor is `0`, the result is the dividend
--|   rather than an error.
--|
--|   This is the core implementation of `Nat.mod`. It computes the correct result for any two
--|   closed natural numbers, but it does not have some convenient [definitional
--|   reductions](https://lean-
--|   …
-- The implementation of `Nat.mod`, with the same junk value `a % 0 = a`.
declare_well_defined (a b : Nat) : Nat.modCore a b if 0 < b

--| def Nat.mod : Nat → Nat → Nat
--|   The modulo operator, which computes the remainder when dividing one natural number by another.
--|   Usually accessed via the `%` operator. When the divisor is `0`, the result is the dividend
--|   rather than an error.
--|
--|   `Nat.mod` is a wrapper around `Nat.modCore` that special-cases two situations, giving better
--|   definitional reductions:
--|   * `Nat.mod 0 m` should reduce to `0`, for all terms `m : Nat`.
--|   …
-- Questionable: `a % 0 = a` is documented, but there is no remainder modulo `0`.
declare_well_defined (a b : Nat) : Nat.mod a b if 0 < b

--| def Char.ofNat (n : Nat) : Char
--|   Converts a `Nat` into a `Char`. If the `Nat` does not encode a valid Unicode scalar value,
--|   `'\0'` is returned instead.
-- `'\0'` for a `Nat` that is not a Unicode scalar value.
declare_well_defined (n : Nat) : Char.ofNat n if n.isValidChar

--| def List.set.{u_1} {α : Type u_1} (l : List α) (n : Nat) (a : α) : List α
--|   Replaces the value at (zero-based) index `n` in `l` with `a`. If the index is out of bounds,
--|   then the list is returned unmodified.
--|
--|   Examples:
--|   * `["water", "coffee", "soda", "juice"].set 1 "tea" = ["water", "tea", "soda", "juice"]`
--|   * `["water", "coffee", "soda", "juice"].set 4 "tea" = ["water", "coffee", "soda", "juice"]`
-- Questionable: an out-of-bounds `set` documentedly returns `l` unchanged.
declare_well_defined {α : Type _} (l : List α) (n : Nat) (a : α) : l.set n a if
    n < l.length

--| opaque Array.get!InternalBorrowed.{u} {α : Type u} [Inhabited α] (a : Array α) (i : Nat) : α
--|   Version of `Array.get!Internal` that does not increment the reference count of its result.
--|
--|   This is only intended for direct use by the compiler.
-- trusted: no value (an `opaque`)
declare_well_defined trusted {α : Type _} [Inhabited α] (a : Array α) (i : Nat) :
    a.get!InternalBorrowed i if i < a.size

--| def Array.get!Internal.{u} {α : Type u} [Inhabited α] (a : Array α) (i : Nat) : α
--|   Use the indexing notation `a[i]!` instead.
--|
--|   Access an element from an array, or panic if the index is out of bounds.
-- What `a[i]!` unfolds to; panics (value `default`) out of bounds.
declare_well_defined {α : Type _} [Inhabited α] (a : Array α) (i : Nat) :
    a.get!Internal i if i < a.size

--| def Array.extract.{u_1} {α : Type u_1} (as : Array α) (start : Nat := 0)
--|    (stop : Nat := as.size) : Array α
--|   Returns the slice of `as` from indices `start` to `stop` (exclusive). The resulting array has
--|   size `(min stop as.size) - start`.
--|
--|   If `start` is greater or equal to `stop`, the result is empty. If `stop` is greater than the
--|   size of `as`, the size is used instead.
--|
--|   Examples:
--|   …
-- Questionable: `stop` is documentedly clamped to `as.size`, and `start ≥ stop` gives `#[]`.
declare_well_defined {α : Type _} (as : Array α) (start stop : Nat) :
    as.extract start stop if [start ≤ stop, stop ≤ as.size]

--| def panicCore.{u} {α : Sort u} [Inhabited α] (msg : String) : α
--|   Auxiliary definition for `panic`.
-- Always junk: the value is `default`.
declare_well_defined {α : Sort _} [Inhabited α] (msg : String) : (panicCore msg : α) if
    False

--| def panic.{u} {α : Sort u} [Inhabited α] (msg : String) : α
--|   `(panic "msg" : α)` has a built-in implementation which prints `msg` to the error buffer. It
--|   *does not* terminate execution, and because it is a safe function, it still has to return an
--|   element of `α`, so it takes `[Inhabited α]` and returns `default`. It is primarily intended
--|   for debugging in pure contexts, and assertion failures.
--|
--|   Because this is a pure function with side effects, it is marked as `@[never_extract]` so that
--|   the compiler will not perform common sub-expression elimination and other optimizations that
--|   assume that the expression is pure.
-- Always junk: the value is `default`.
declare_well_defined {α : Sort _} [Inhabited α] (msg : String) : (panic msg : α) if False

/-! ## Tags of operations not declared in this module -/
