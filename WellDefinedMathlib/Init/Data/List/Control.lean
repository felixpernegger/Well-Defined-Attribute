module

public import Init.Data.List.Control
import all Init.Data.List.Control
public import WellDefined
public import WellDefinedMathlib.Init.Data.Array.GetLit

/-!
# Well-definedness tags for `Init.Data.List.Control`

Mirror of `Init.Data.List.Control` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.List.Control`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def List.mapM.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m β) (as : List α) : m (List β)
--|   Applies the monadic action `f` to every element in the list, left-to-right, and returns the
--|   list of results.
--|
--|   This implementation is tail recursive. `List.mapM'` is a non-tail-recursive variant that may
--|   be more convenient to reason about. `List.forM` is the variant that discards the results and
--|   `List.mapA` is the variant that works with `Applicative`.
-- skip: monadic

--| def List.mapM.loop.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m β) : List α → List β → m (List β)
-- skip: monadic

--| def List.mapA.{u, v, w} {m : Type u → Type v} [Applicative m] {α : Type w} {β : Type u}
--|    (f : α → m β) : List α → m (List β)
--|   Applies the applicative action `f` on every element in the list, left-to-right, and returns
--|   the list of results.
--|
--|   If `m` is also a `Monad`, then using `mapM` can be more efficient.
--|
--|   See `List.forA` for the variant that discards the results. See `List.mapM` for the variant
--|   that works with `Monad`.
--|   …
-- skip: monadic

--| def List.forM.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} (as : List α)
--|    (f : α → m PUnit) : m PUnit
--|   Applies the monadic action `f` to every element in the list, in order.
--|
--|   `List.mapM` is a variant that collects results. `List.forA` is a variant that works on any
--|   `Applicative`.
-- skip: monadic

--| def List.forA.{u, v, w} {m : Type u → Type v} [Applicative m] {α : Type w} (as : List α)
--|    (f : α → m PUnit) : m PUnit
--|   Applies the applicative action `f` to every element in the list, in order.
--|
--|   If `m` is also a `Monad`, then using `List.forM` can be more efficient.
--|
--|   `List.mapA` is a variant that collects results.
-- skip: monadic

--| def List.zipWithM.{u, v, w, x} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type x}
--|    {γ : Type u} (f : α → β → m γ) (as : List α) (bs : List β) : m (List γ)
--|   Applies the monadic action `f` to the corresponding elements of two lists, left-to-right,
--|   stopping at the end of the shorter list. `zipWithM f as bs` is equivalent to `mapM id (zipWith
--|   f as bs)` for lawful `Monad` instances.
--|
--|   This implementation is tail recursive. `List.zipWithM'` is a non-tail-recursive variant that
--|   may be more convenient to reason about.
-- skip: monadic

--| def List.zipWithM.loop.{u, v, w, x} {m : Type u → Type v} [Monad m] {α : Type w}
--|    {β : Type x} {γ : Type u} (f : α → β → m γ) : List α → List β → Array γ → m (List γ)
-- skip: monadic

--| def List.filterAuxM.{v} {m : Type → Type v} [Monad m] {α : Type} (f : α → m Bool) :
--|    List α → List α → m (List α)
-- skip: monadic

--| def List.filterM.{v} {m : Type → Type v} [Monad m] {α : Type} (p : α → m Bool)
--|    (as : List α) : m (List α)
--|   Applies the monadic predicate `p` to every element in the list, in order from left to right,
--|   and returns the list of elements for which `p` returns `true`.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: monadic

--| def List.filterRevM.{v} {m : Type → Type v} [Monad m] {α : Type} (p : α → m Bool)
--|    (as : List α) : m (List α)
--|   Applies the monadic predicate `p` on every element in the list in reverse order, from right to
--|   left, and returns those elements for which `p` returns `true`. The elements of the returned
--|   list are in the same order as in the input list.
--|
--|   Example:
--|   ```lean example
--|   #eval [1, 2, 5, 2, 7, 7].filterRevM fun x => do
--|   …
-- skip: monadic

--| def List.filterMapM.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m (Option β)) (as : List α) : m (List β)
--|   Applies a monadic function that returns an `Option` to each element of a list, collecting the
--|   non-`none` values.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: monadic

--| def List.filterMapM.loop.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w}
--|    {β : Type u} (f : α → m (Option β)) : List α → List β → m (List β)
-- skip: monadic

--| def List.flatMapM.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m (List β)) (as : List α) : m (List β)
--|   Applies a monadic function that returns a list to each element of a list, from left to right,
--|   and concatenates the resulting lists.
-- skip: monadic

--| def List.flatMapM.loop.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m (List β)) : List α → List (List β) → m (List β)
-- skip: monadic

--| def List.foldlM.{u, v, w} {m : Type u → Type v} [Monad m] {s : Type u} {α : Type w}
--|    (f : s → α → m s) (init : s) : List α → m s
--|   Folds a monadic function over a list from the left, accumulating a value starting with `init`.
--|   The accumulated value is combined with the each element of the list in order, using `f`.
--|
--|   Example:
--|   ```lean example
--|   example [Monad m] (f : α → β → m α) :
--|       List.foldlM (m := m) f x₀ [a, b, c] = (do
--|   …
-- skip: monadic

--| def List.foldrM.{u, v, w} {m : Type u → Type v} [Monad m] {s : Type u} {α : Type w}
--|    (f : α → s → m s) (init : s) (l : List α) : m s
--|   Folds a monadic function over a list from the right, accumulating a value starting with
--|   `init`. The accumulated value is combined with the each element of the list in reverse order,
--|   using `f`.
--|
--|   Example:
--|   ```lean example
--|   example [Monad m] (f : α → β → m β) :
--|   …
-- skip: monadic

--| def List.firstM.{u, v, w} {m : Type u → Type v} [Alternative m] {α : Type w} {β : Type u}
--|    (f : α → m β) : List α → m β
--|   Maps `f` over the list and collects the results with `<|>`. The result for the end of the list
--|   is `failure`.
--|
--|   Examples:
--|   * `[[], [1, 2], [], [2]].firstM List.head? = some 1`
--|   * `[[], [], []].firstM List.head? = none`
--|   * `[].firstM List.head? = none`
-- skip: monadic

--| def List.anyM.{u, v} {m : Type → Type u} [Monad m] {α : Type v} (p : α → m Bool)
--|    (l : List α) : m Bool
--|   Returns true if the monadic predicate `p` returns `true` for any element of `l`.
--|
--|   `O(|l|)`. Short-circuits upon encountering the first `true`. The elements in `l` are examined
--|   in order from left to right.
-- skip: monadic

--| def List.allM.{u, v} {m : Type → Type u} [Monad m] {α : Type v} (p : α → m Bool)
--|    (l : List α) : m Bool
--|   Returns true if the monadic predicate `p` returns `true` for every element of `l`.
--|
--|   `O(|l|)`. Short-circuits upon encountering the first `false`. The elements in `l` are examined
--|   in order from left to right.
-- skip: monadic

--| def List.findM?.{u} {m : Type → Type u} [Monad m] {α : Type} (p : α → m Bool) :
--|    List α → m (Option α)
--|   Returns the first element of the list for which the monadic predicate `p` returns `true`, or
--|   `none` if no such element is found. Elements of the list are checked in order.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: monadic

--| def List.findSomeM?.{u, v, w} {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
--|    (f : α → m (Option β)) : List α → m (Option β)
--|   Returns the first non-`none` result of applying the monadic function `f` to each element of
--|   the list, in order. Returns `none` if `f` returns `none` for all elements.
--|
--|   `O(|l|)`.
--|
--|   Example:
--|   ```lean example
--|   …
-- skip: monadic

--| def List.forIn'.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (as : List α) (init : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β
-- skip: monadic

--| def List.forIn'.loop.{u, v, w} {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
--|    (as : List α) (f : (a : α) → a ∈ as → β → m (ForInStep β)) (as' : List α) (b : β) :
--|    (∃ bs, bs ++ as' = as) → m β
-- skip: monadic

--| instance List.instForIn'InferInstanceMembershipOfMonad.{u_1, u_2, u_3}
--|    {m : Type u_1 → Type u_2} {α : Type u_3} [Monad m] :
--|    ForIn' m (List α) α inferInstance

--| instance List.instForMOfMonad.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    [Monad m] : ForM m (List α) α

--| instance List.instFunctor.{u_1} : Functor List

/-! ## Tags of operations not declared in this module -/
