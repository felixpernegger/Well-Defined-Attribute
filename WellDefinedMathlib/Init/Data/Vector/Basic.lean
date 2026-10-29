module

public import Init.Data.Vector.Basic
import all Init.Data.Vector.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.MinMax
public import WellDefinedMathlib.Init.Data.Array.OfFn
public import WellDefinedMathlib.Init.Data.List.MapIdx
public import WellDefinedMathlib.Init.Data.Range.Polymorphic.Basic

/-!
# Well-definedness tags for `Init.Data.Vector.Basic`

Mirror of `Init.Data.Vector.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Vector.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def instDecidableEqVector.decEq.{u_1} {α✝ : Type u_1} {n✝ : Nat} [DecidableEq α✝]
--|    (x✝ x✝¹ : Vector α✝ n✝) : Decidable (x✝ = x✝¹)
-- total

--| abbrev Array.toVector.{u_1} {α : Type u_1} (xs : Array α) : Vector α xs.size
--|   Converts an array to a vector. The resulting vector's size is the array's size.
-- total

--| abbrev Vector.size.{u_1} {α : Type u_1} {n : Nat} : Vector α n → Nat
--|   The size of a vector.
-- total

--| def Vector.Vector.repr.{u} {α : Type u} [Repr α] {n : Nat} (xs : Vector α n) : Std.Format
-- total

--| def Vector.toList.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : List α
--|   Convert a vector to a list.
-- total

--| def Vector.elimAsArray.{u, u_1} {α : Type u_1} {n : Nat} {motive : Vector α n → Sort u}
--|    (mk : (xs : Array α) → (ha : xs.size = n) → motive (Vector.mk xs ha))
--|    (xs : Vector α n) : motive xs
--|   Custom eliminator for `Vector α n` through `Array α`
-- total

--| def Vector.elimAsList.{u, u_1} {α : Type u_1} {n : Nat} {motive : Vector α n → Sort u}
--|    (mk : (l : List α) → (ha : l.length = n) → motive (Vector.mk { toList := l } ha))
--|    (xs : Vector α n) : motive xs
--|   Custom eliminator for `Vector α n` through `List α`
-- total

--| def Vector.emptyWithCapacity.{u_1} {α : Type u_1} (capacity : Nat) : Vector α 0
--|   Make an empty vector with pre-allocated capacity.
-- total

--| def Vector.replicate.{u_1} {α : Type u_1} (n : Nat) (v : α) : Vector α n
--|   Makes a vector of size `n` with all cells containing `v`.
-- total

--| def Vector.singleton.{u_1} {α : Type u_1} (v : α) : Vector α 1
--|   Returns a vector of size `1` with element `v`.
-- total

--| def Vector.get.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Fin n) : α
--|   Get an element of a vector using a `Fin` index.
-- total

--| def Vector.uget.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : USize)
--|    (h : i.toNat < n) : α
--|   Get an element of a vector using a `USize` index and a proof that the index is within bounds.
-- total

--| instance Vector.instGetElemNatLt.{u_1} {α : Type u_1} {n : Nat} :
--|    GetElem (Vector α n) Nat α fun x i ↦ i < n

--| def Vector.contains.{u_1} {α : Type u_1} {n : Nat} [BEq α] (xs : Vector α n) (a : α) :
--|    Bool
--|   Check if there is an element which satisfies `a == ·`.
-- total

--| instance Vector.instMembership.{u_1} {α : Type u_1} {n : Nat} : Membership α (Vector α n)

--| def Vector.getD.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (default : α) :
--|    α
--|   Get an element of a vector using a `Nat` index. Returns the given default value if the index
--|   is out of bounds.
-- total

--| def Vector.back!.{u_1} {α : Type u_1} {n : Nat} [Inhabited α] (xs : Vector α n) : α
--|   The last element of a vector. Panics if the vector is empty.
-- Panics (value `default`) on the empty vector.
declare_well_defined {α : Type _} {n : Nat} [Inhabited α] (xs : Vector α n) : xs.back! if n ≠ 0

--| def Vector.back?.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : Option α
--|   The last element of a vector, or `none` if the vector is empty.
-- total

--| def Vector.back.{u_1} {n : Nat} {α : Type u_1} [NeZero n] (xs : Vector α n) : α
--|   The last element of a non-empty vector.
-- total

--| def Vector.head.{u_1} {n : Nat} {α : Type u_1} [NeZero n] (xs : Vector α n) : α
--|   The first element of a non-empty vector.
-- total

--| def Vector.push.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (x : α) :
--|    Vector α (n + 1)
--|   Push an element `x` to the end of a vector.
-- total

--| def Vector.pop.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : Vector α (n - 1)
--|   Remove the last element of a vector.
-- Questionable: on the empty vector this returns the empty vector.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) : xs.pop if n ≠ 0

--| def Vector.markLinear.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : Vector α n
--|   Marks a vector as linear, which is a no-op logically.
--|
--|   At runtime the vector is first made unique, copying it if the reference is not already unique,
--|   and then marked. If the environment variable `LEAN_ABORT_ON_NONLINEAR` is set, every non-
--|   linear use from that point on causes a panic instead of a silent copy.
--|
--|   To debug where the non-linearity is coming from you can set a breakpoint on
--|   `lean_internal_panic`.
-- skip: runtime (no-op logically)

--| def Vector.propagateMark.{u, v} {n m : Nat} {α : Type u} {β : Type v} (xs : Vector α n)
--|    (ys : Vector β m) : Vector β m
--|   Returns `ys`, propagating the linearity marker of `xs` onto it. This is a no-op logically.
--|
--|   See also `Vector.markLinear`.
-- skip: runtime (no-op logically)

--| def Vector.set.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (x : α)
--|    (h : i < n := by get_elem_tactic) : Vector α n
--|   Set an element in a vector using a `Nat` index, with a tactic provided proof that the index is
--|   in bounds.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- total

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

--| def Vector.foldlM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {β : Type u_1} {α : Type u_3}
--|    {n : Nat} [Monad m] (f : β → α → m β) (b : β) (xs : Vector α n) : m β
-- skip: monadic

--| def Vector.foldrM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    {n : Nat} [Monad m] (f : α → β → m β) (b : β) (xs : Vector α n) : m β
-- skip: monadic

--| def Vector.foldl.{u_1, u_2} {β : Type u_1} {α : Type u_2} {n : Nat} (f : β → α → β)
--|    (b : β) (xs : Vector α n) : β
-- total

--| def Vector.foldr.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} (f : α → β → β)
--|    (b : β) (xs : Vector α n) : β
-- total

--| def Vector.append.{u_1} {α : Type u_1} {n m : Nat} (xs : Vector α n) (ys : Vector α m) :
--|    Vector α (n + m)
--|   Append two vectors.
-- total

--| instance Vector.instHAppendHAddNat.{u_1} {α : Type u_1} {n m : Nat} :
--|    HAppend (Vector α n) (Vector α m) (Vector α (n + m))

--| def Vector.cast.{u_1} {n m : Nat} {α : Type u_1} (h : n = m) (xs : Vector α n) :
--|    Vector α m
--|   Creates a vector from another with a provably equal length.
-- total

--| def Vector.extract.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (start : Nat := 0)
--|    (stop : Nat := n) : Vector α (min stop n - start)
--|   Extracts the slice of a vector from indices `start` to `stop` (exclusive). If `start ≥ stop`,
--|   the result is empty. If `stop` is greater than the size of the vector, the size is used
--|   instead.
-- Questionable: `stop` is documentedly clamped, and `start ≥ stop` gives the empty vector.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (start stop : Nat) :
    xs.extract start stop if [start ≤ stop, stop ≤ n]

--| def Vector.take.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) :
--|    Vector α (min i n)
--|   Extract the first `i` elements of a vector. If `i` is greater than or equal to the size of the
--|   vector then the vector is returned unchanged.
--|
--|   We immediately simplify this to the `extract` operation, so there is no verification API for
--|   this function.
-- total

--| def Vector.drop.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) :
--|    Vector α (n - i)
--|   Deletes the first `i` elements of a vector. If `i` is greater than or equal to the size of the
--|   vector then the empty vector is returned.
--|
--|   We immediately simplify this to the `extract` operation, so there is no verification API for
--|   this function.
-- total

--| def Vector.shrink.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) :
--|    Vector α (min i n)
--|   Shrinks a vector to the first `m` elements, by repeatedly popping the last element.
--|
--|   We immediately simplify this to the `extract` operation, so there is no verification API for
--|   this function.
-- total

--| def Vector.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} (f : α → β)
--|    (xs : Vector α n) : Vector β n
--|   Maps elements of a vector using the function `f`.
-- total

--| def Vector.mapIdx.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} (f : Nat → α → β)
--|    (xs : Vector α n) : Vector β n
--|   Maps elements of a vector using the function `f`, which also receives the index of the
--|   element.
-- total

--| def Vector.mapFinIdx.{u_1, u_2} {α : Type u_1} {n : Nat} {β : Type u_2} (xs : Vector α n)
--|    (f : (i : Nat) → α → i < n → β) : Vector β n
--|   Maps elements of a vector using the function `f`, which also receives the index of the
--|   element, and the fact that the index is less than the size of the vector.
-- total

--| def Vector.mapM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    {n : Nat} [Monad m] (f : α → m β) (xs : Vector α n) : m (Vector β n)
--|   Map a monadic function over a vector.
-- skip: monadic

--| def Vector.forM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {n : Nat}
--|    [Monad m] (xs : Vector α n) (f : α → m PUnit) : m PUnit
-- skip: monadic

--| def Vector.flatMapM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {n : Nat}
--|    {β : Type u_1} {k : Nat} [Monad m] (xs : Vector α n) (f : α → m (Vector β k)) :
--|    m (Vector β (n * k))
-- skip: monadic

--| def Vector.mapFinIdxM.{u, v, w} {n : Nat} {α : Type u} {β : Type v} {m : Type v → Type w}
--|    [Monad m] (xs : Vector α n) (f : (i : Nat) → α → i < n → m β) : m (Vector β n)
--|   Variant of `mapIdxM` which receives the index `i` along with the bound `i < n.
-- skip: monadic

--| def Vector.mapFinIdxM.map.{u, v, w} {n : Nat} {α : Type u} {β : Type v}
--|    {m : Type v → Type w} [Monad m] (xs : Vector α n) (f : (i : Nat) → α → i < n → m β)
--|    (i j : Nat) (inv : i + j = n) (ys : Vector β (n - i)) : m (Vector β n)
-- skip: monadic

--| def Vector.mapIdxM.{u, v, w} {n : Nat} {α : Type u} {β : Type v} {m : Type v → Type w}
--|    [Monad m] (f : Nat → α → m β) (xs : Vector α n) : m (Vector β n)
-- skip: monadic

--| def Vector.firstM.{u, v, w} {β : Type v} {n : Nat} {α : Type u} {m : Type v → Type w}
--|    [Alternative m] (f : α → m β) (xs : Vector α n) : m β
-- skip: monadic

--| def Vector.flatten.{u_1} {α : Type u_1} {n m : Nat} (xs : Vector (Vector α n) m) :
--|    Vector α (m * n)
-- total

--| def Vector.flatMap.{u_1, u_2} {α : Type u_1} {n : Nat} {β : Type u_2} {m : Nat}
--|    (xs : Vector α n) (f : α → Vector β m) : Vector β (n * m)
-- total

--| def Vector.zipIdx.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (k : Nat := 0) :
--|    Vector (α × Nat) n
-- total

--| def Vector.zip.{u_1, u_2} {α : Type u_1} {n : Nat} {β : Type u_2} (as : Vector α n)
--|    (bs : Vector β n) : Vector (α × β) n
-- total

--| def Vector.zipWith.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {φ : Type u_3} {n : Nat}
--|    (f : α → β → φ) (as : Vector α n) (bs : Vector β n) : Vector φ n
--|   Maps corresponding elements of two vectors of equal size using the function `f`.
-- total

--| def Vector.unzip.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat}
--|    (xs : Vector (α × β) n) : Vector α n × Vector β n
-- total

--| def Vector.ofFn.{u_1} {n : Nat} {α : Type u_1} (f : Fin n → α) : Vector α n
--|   The vector of length `n` whose `i`-th element is `f i`.
-- total

--| def Vector.swap.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i j : Nat)
--|    (hi : i < n := by get_elem_tactic) (hj : j < n := by get_elem_tactic) : Vector α n
--|   Swap two elements of a vector using `Fin` indices.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- total

--| def Vector.swapIfInBounds.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i j : Nat) :
--|    Vector α n
--|   Swap two elements of a vector using `Nat` indices. Panics if either index is out of bounds.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- The docstring says it panics out of bounds (the name says it is a no-op).
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i j : Nat) :
    xs.swapIfInBounds i j if [i < n, j < n]

--| def Vector.swapAt.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (x : α)
--|    (hi : i < n := by get_elem_tactic) : α × Vector α n
--|   Swaps an element of a vector with a given value using a `Fin` index. The original value is
--|   returned along with the updated vector.
--|
--|   This will perform the update destructively provided that the vector has a reference count of
--|   1.
-- total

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

--| def Vector.range (n : Nat) : Vector Nat n
--|   The vector `#v[0, 1, 2, ..., n-1]`.
-- total

--| def Vector.range' (start size : Nat) (step : Nat := 1) : Vector Nat size
--|   The vector `#v[start, start + step, start + 2 * step, ..., start + (size - 1) * step]`.
-- total

--| def Vector.isEqv.{u_1} {α : Type u_1} {n : Nat} (xs ys : Vector α n) (r : α → α → Bool) :
--|    Bool
--|   Compares two vectors of the same size using a given boolean relation `r`. `isEqv v w r`
--|   returns `true` if and only if `r v[i] w[i]` is true for all indices `i`.
-- total

--| instance Vector.instBEq.{u_1} {α : Type u_1} {n : Nat} [BEq α] : BEq (Vector α n)

--| def Vector.reverse.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) : Vector α n
--|   Reverse the elements of a vector.
-- total

--| def Vector.eraseIdx.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat)
--|    (h : i < n := by get_elem_tactic) : Vector α (n - 1)
--|   Delete an element of a vector using a `Nat` index and a tactic provided proof.
-- total

--| def Vector.eraseIdx!.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) :
--|    Vector α (n - 1)
--|   Delete an element of a vector using a `Nat` index. Panics if the index is out of bounds.
-- Panics (value `default`, resp. the input) out of bounds.
declare_well_defined {α : Type _} {n : Nat} (xs : Vector α n) (i : Nat) :
    xs.eraseIdx! i if i < n

--| def Vector.insertIdx.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (i : Nat) (x : α)
--|    (h : i ≤ n := by get_elem_tactic) : Vector α (n + 1)
--|   Insert an element into a vector using a `Nat` index and a tactic provided proof.
-- total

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

--| def Vector.finIdxOf?.{u_1} {α : Type u_1} {n : Nat} [BEq α] (xs : Vector α n) (x : α) :
--|    Option (Fin n)
--|   Finds the first index of a given value in a vector using `==` for comparison. Returns `none`
--|   if the no element of the index matches the given value.
-- total

--| def Vector.findFinIdx?.{u_1} {α : Type u_1} {n : Nat} (p : α → Bool) (xs : Vector α n) :
--|    Option (Fin n)
--|   Finds the first index of a given value in a vector using a predicate. Returns `none` if the no
--|   element of the index matches the given value.
-- total

--| def Vector.findM? {n : Nat} {α : Type} {m : Type → Type} [Monad m] (f : α → m Bool)
--|    (as : Vector α n) : m (Option α)
--|   Note that the universe level is constrained to `Type` here, to avoid having to have the
--|   predicate live in `p : α → m (ULift Bool)`.
-- skip: monadic

--| def Vector.findSomeM?.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    {β : Type u_1} {n : Nat} [Monad m] (f : α → m (Option β)) (as : Vector α n) :
--|    m (Option β)
-- skip: monadic

--| def Vector.findRevM? {n : Nat} {α : Type} {m : Type → Type} [Monad m] (f : α → m Bool)
--|    (as : Vector α n) : m (Option α)
--|   Note that the universe level is constrained to `Type` here, to avoid having to have the
--|   predicate live in `p : α → m (ULift Bool)`.
-- skip: monadic

--| def Vector.findSomeRevM?.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    {β : Type u_1} {n : Nat} [Monad m] (f : α → m (Option β)) (as : Vector α n) :
--|    m (Option β)
-- skip: monadic

--| def Vector.find? {n : Nat} {α : Type} (f : α → Bool) (as : Vector α n) : Option α
-- total

--| def Vector.findRev? {n : Nat} {α : Type} (f : α → Bool) (as : Vector α n) : Option α
-- total

--| def Vector.findSome?.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat} (f : α → Option β)
--|    (as : Vector α n) : Option β
-- total

--| def Vector.findSomeRev?.{u_1, u_2} {α : Type u_1} {β : Type u_2} {n : Nat}
--|    (f : α → Option β) (as : Vector α n) : Option β
-- total

--| def Vector.isPrefixOf.{u_1} {α : Type u_1} {m n : Nat} [BEq α] (xs : Vector α m)
--|    (ys : Vector α n) : Bool
--|   Returns `true` when `xs` is a prefix of the vector `ys`.
-- total

--| def Vector.anyM.{u_1, u_2} {m : Type → Type u_1} {α : Type u_2} {n : Nat} [Monad m]
--|    (p : α → m Bool) (xs : Vector α n) : m Bool
--|   Returns `true` with the monad if `p` returns `true` for any element of the vector.
-- skip: monadic

--| def Vector.allM.{u_1, u_2} {m : Type → Type u_1} {α : Type u_2} {n : Nat} [Monad m]
--|    (p : α → m Bool) (xs : Vector α n) : m Bool
--|   Returns `true` with the monad if `p` returns `true` for all elements of the vector.
-- skip: monadic

--| def Vector.any.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (p : α → Bool) : Bool
--|   Returns `true` if `p` returns `true` for any element of the vector.
-- total

--| def Vector.all.{u_1} {α : Type u_1} {n : Nat} (xs : Vector α n) (p : α → Bool) : Bool
--|   Returns `true` if `p` returns `true` for all elements of the vector.
-- total

--| def Vector.countP.{u_1} {α : Type u_1} {n : Nat} (p : α → Bool) (xs : Vector α n) : Nat
--|   Count the number of elements of a vector that satisfy the predicate `p`.
-- total

--| def Vector.count.{u_1} {α : Type u_1} {n : Nat} [BEq α] (a : α) (xs : Vector α n) : Nat
--|   Count the number of elements of a vector that are equal to `a`.
-- total

--| def Vector.replace.{u_1} {α : Type u_1} {n : Nat} [BEq α] (xs : Vector α n) (a b : α) :
--|    Vector α n
-- total

--| def Vector.sum.{u_1} {α : Type u_1} {n : Nat} [Add α] [Zero α] (xs : Vector α n) : α
--|   Computes the sum of the elements of a vector.
--|
--|   Examples:
--|   * `#v[a, b, c].sum = a + (b + (c + 0))`
--|   * `#v[1, 2, 5].sum = 8`
-- total

--| def Vector.prod.{u_1} {α : Type u_1} {n : Nat} [Mul α] [One α] (xs : Vector α n) : α
--|   Computes the product of the elements of a vector.
--|
--|   Examples:
--|   * `#v[a, b, c].prod = a * (b * (c * 1))`
--|   * `#v[1, 2, 5].prod = 10`
-- total

--| def Vector.leftpad.{u_1} {α : Type u_1} {m : Nat} (n : Nat) (a : α) (xs : Vector α m) :
--|    Vector α (max n m)
--|   Pad a vector on the left with a given element.
--|
--|   Note that we immediately simplify this to an `++` operation, and do not provide separate
--|   verification theorems.
-- total

--| def Vector.rightpad.{u_1} {α : Type u_1} {m : Nat} (n : Nat) (a : α) (xs : Vector α m) :
--|    Vector α (max n m)
--|   Pad a vector on the right with a given element.
--|
--|   Note that we immediately simplify this to an `++` operation, and do not provide separate
--|   verification theorems.
-- total

--| instance Vector.instForIn'InferInstanceMembershipOfMonad.{u_1, u_2, u_3}
--|    {m : Type u_1 → Type u_2} {α : Type u_3} {n : Nat} [Monad m] :
--|    ForIn' m (Vector α n) α inferInstance

--| instance Vector.instForMOfMonad.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    {n : Nat} [Monad m] : ForM m (Vector α n) α

--| instance Vector.instLT.{u_1} {α : Type u_1} {n : Nat} [LT α] : LT (Vector α n)

--| instance Vector.instLE.{u_1} {α : Type u_1} {n : Nat} [LT α] : LE (Vector α n)

--| def Vector.lex.{u_1} {α : Type u_1} {n : Nat} [BEq α] (xs ys : Vector α n)
--|    (lt : α → α → Bool := by exact (· < ·)) : Bool
--|   Lexicographic comparator for vectors.
--|
--|   `lex v w lt` is true if
--|   - `v` is pairwise equivalent via `==` to `w`, or
--|   - there is an index `i` such that `lt v[i] w[i]`, and for all `j < i`, `v[j] == w[j]`.
-- total

/-! ## Tags of operations not declared in this module -/
