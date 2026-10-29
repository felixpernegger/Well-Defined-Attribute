module

public import Init.Data.Option.Basic
import all Init.Data.Option.Basic
public import WellDefined
public import WellDefinedMathlib.Init.Core

/-!
# Well-definedness tags for `Init.Data.Option.Basic`

Mirror of `Init.Data.Option.Basic` (see `scripts/mirror.py`). The imports and the `--|` lines (a
checklist of the declarations of `Init.Data.Option.Basic`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Option.instBEq.beq.{u_1} {α✝ : Type u_1} [BEq α✝] : Option α✝ → Option α✝ → Bool
-- total

--| instance Option.instBEq.{u_1} {α✝ : Type u_1} [BEq α✝] : BEq (Option α✝)

--| def Option.getM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Alternative m] :
--|    Option α → m α
--|   Lifts an optional value to any `Alternative`, sending `none` to `failure`.
-- total

--| def Option.isSome.{u_1} {α : Type u_1} : Option α → Bool
--|   Returns `true` on `some x` and `false` on `none`.
-- total

--| def Option.isNone.{u_1} {α : Type u_1} : Option α → Bool
--|   Returns `true` on `none` and `false` on `some x`.
--|
--|   This function is more flexible than `(· == none)` because it does not require a `BEq α`
--|   instance.
--|
--|   Examples:
--|   * `(none : Option Nat).isNone = true`
--|   * `(some Nat.add).isNone = false`
-- total

--| def Option.isEqSome.{u_1} {α : Type u_1} [BEq α] : Option α → α → Bool
--|   Checks whether an optional value is both present and equal to some other value.
--|
--|   Given `x? : Option α` and `y : α`, `x?.isEqSome y` is equivalent to `x? == some y`. It is more
--|   efficient because it avoids an allocation.
-- total

--| def Option.bind.{u_1, u_2} {α : Type u_1} {β : Type u_2} :
--|    Option α → (α → Option β) → Option β
--|   Sequencing of `Option` computations.
--|
--|   From the perspective of `Option` as computations that might fail, this function sequences
--|   potentially-failing computations, failing if either fails. From the perspective of `Option` as
--|   a collection with at most one element, the function is applied to the element if present, and
--|   the final result is empty if either the initial or the resulting collections are empty.
--|
--|   …
-- total

--| def Option.bindM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Pure m] (f : α → m (Option β)) : Option α → m (Option β)
--|   Runs the monadic action `f` on `o`'s value, if any, and returns the result, or  `none` if
--|   there is no value.
--|
--|   From the perspective of `Option` as a collection with at most one element, the monadic the
--|   function is applied to the element if present, and the final result is empty if either the
--|   initial or the resulting collections are empty.
-- total

--| def Option.mapM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Applicative m] (f : α → m β) : Option α → m (Option β)
--|   Applies a function in some applicative functor to an optional value, returning `none` with no
--|   effects if the value is missing.
--|
--|   Runs a monadic function `f` on an optional value, returning the result. If the optional value
--|   is `none`, the function is not called and the result is also `none`.
--|
--|   From the perspective of `Option` as a container with at most one element, this is analogous to
--|   …
-- total

--| def Option.mapA.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} {β : Type u_1}
--|    [Applicative m] (f : α → m β) : Option α → m (Option β)
--|   Applies a function in some applicative functor to an optional value, returning `none` with no
--|   effects if the value is missing.
--|
--|   This is an alias for `Option.mapM`, which already works for applicative functors.
-- total

--| def Option.filterM.{u_1} {m : Type → Type u_1} {α : Type} [Applicative m]
--|    (p : α → m Bool) : Option α → m (Option α)
--|   Keeps an optional value only if it satisfies a monadic Boolean predicate.
--|
--|   If `Option` is thought of as a collection that contains at most one element, then
--|   `Option.filterM` is analogous to `List.filterM`.
-- total

--| def Option.filter.{u_1} {α : Type u_1} (p : α → Bool) : Option α → Option α
--|   Keeps an optional value only if it satisfies a Boolean predicate.
--|
--|   If `Option` is thought of as a collection that contains at most one element, then
--|   `Option.filter` is analogous to `List.filter` or `Array.filter`.
--|
--|   Examples:
--|   * `(some 5).filter (· % 2 == 0) = none`
--|   …
-- total

--| def Option.all.{u_1} {α : Type u_1} (p : α → Bool) : Option α → Bool
--|   Checks whether an optional value either satisfies a Boolean predicate or is `none`.
--|
--|   Examples:
--|   * `(some 33).all (· % 2 == 0) = false
--|   * `(some 22).all (· % 2 == 0) = true
--|   * `none.all (fun x : Nat => x % 2 == 0) = true
-- total

--| def Option.any.{u_1} {α : Type u_1} (p : α → Bool) : Option α → Bool
--|   Checks whether an optional value is not `none` and satisfies a Boolean predicate.
--|
--|   Examples:
--|   * `(some 33).any (· % 2 == 0) = false
--|   * `(some 22).any (· % 2 == 0) = true
--|   * `none.any (fun x : Nat => true) = false
-- total

--| def Option.orElse.{u_1} {α : Type u_1} : Option α → (Unit → Option α) → Option α
--|   Implementation of `OrElse`'s `<|>` syntax for `Option`. If the first argument is `some a`,
--|   returns `some a`, otherwise evaluates and returns the second argument.
--|
--|   See also `or` for a version that is strict in the second argument.
-- total

--| instance Option.instOrElse.{u_1} {α : Type u_1} : OrElse (Option α)

--| def Option.or.{u_1} {α : Type u_1} : Option α → Option α → Option α
--|   Returns the first of its arguments that is `some`, or `none` if neither is `some`.
--|
--|   This is similar to the `<|>` operator, also known as `OrElse.orElse`, but both arguments are
--|   always evaluated without short-circuiting.
-- total

--| def Option.lt.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : α → β → Prop) :
--|    Option α → Option β → Prop
--|   Lifts an ordering relation to `Option`, such that `none` is the least element.
--|
--|   It can be understood as adding a distinguished least element, represented by `none`, to both
--|   `α` and `β`.
--|
--|   This definition is part of the implementation of the `LT (Option α)` instance. However,
--|   because it can be used with heterogeneous relations, it is sometimes useful on its own.
--|   …
-- total

--| def Option.le.{u_1, u_2} {α : Type u_1} {β : Type u_2} (r : α → β → Prop) :
--|    Option α → Option β → Prop
-- total

--| def Option.SomeLtNone.lt.{u_1, u_2} {β : Type u_1} {α : Type u_2} (r : α → β → Prop) :
--|    Option α → Option β → Prop
--|   Lifts an ordering relation to `Option` such that `none` is the *greatest* element.
--|
--|   It can be understood as adding a distinguished greatest element, represented by `none`, to
--|   both `α` and `β`.
--|
--|   Caution: Given `LT α`, `Option.SomeLtNone.lt LT.lt` differs from the `LT (Option α)` instance,
--|   which is implemented by `Option.lt Lt.lt`.
--|   …
-- total

--| def Option.SomeLtNone.le.{u_1, u_2} {β : Type u_1} {α : Type u_2} (r : α → β → Prop) :
--|    Option α → Option β → Prop
--|   Lifts an ordering relation to `Option` such that `none` is the *greatest* element.
--|
--|   It can be understood as adding a distinguished greatest element, represented by `none`, to
--|   both `α` and `β`.
--|
--|   Caution: Given `LE α`, `Option.SomeLtNone.le LE.le` differs from the `LE (Option α)` instance,
--|   which is implemented by `Option.le LE.le`.
--|   …
-- total

--| def Option.merge.{u_1} {α : Type u_1} (fn : α → α → α) : Option α → Option α → Option α
--|   Applies a function to a two optional values if both are present. Otherwise, if one value is
--|   present, it is returned and the function is not used.
--|
--|   The value is `some (fn a b)` if the inputs are `some a` and `some b`. Otherwise, the behavior
--|   is equivalent to `Option.orElse`: if only one input is `some x`, then the value is `some x`,
--|   and if both are `none`, then the value is `none`.
--|
--|   …
-- total

--| def Option.elim.{u_1, u_2} {α : Type u_1} {β : Sort u_2} : Option α → β → (α → β) → β
--|   A case analysis function for `Option`.
--|
--|   Given a value for `none` and a function to apply to the contents of `some`, `Option.elim`
--|   checks which constructor a given `Option` consists of, and uses the appropriate argument.
--|
--|   `Option.elim` is an elimination principle for `Option`. In particular, it is a non-dependent
--|   version of `Option.recOn`. It can also be seen as a combination of `Option.map` and
--|   …
-- total

--| def Option.get.{u} {α : Type u} (o : Option α) : o.isSome = true → α
--|   Extracts the value from an option that can be proven to be `some`.
-- total

--| def Option.guard.{u_1} {α : Type u_1} (p : α → Bool) (a : α) : Option α
--|   Returns `none` if a value doesn't satisfy a Boolean predicate, or the value itself otherwise.
--|
--|   From the perspective of `Option` as computations that might fail, this function is a run-time
--|   assertion operator in the `Option` monad.
--|
--|   Examples:
--|   * `Option.guard (· > 2) 1 = none`
--|   * `Option.guard (· > 2) 5 = some 5`
-- total

--| def Option.toList.{u_1} {α : Type u_1} : Option α → List α
--|   Converts an optional value to a list with zero or one element.
--|
--|   Examples:
--|   * `(some "value").toList = ["value"]`
--|   * `none.toList = []`
-- total

--| def Option.toArray.{u_1} {α : Type u_1} : Option α → Array α
--|   Converts an optional value to an array with zero or one element.
--|
--|   Examples:
--|   * `(some "value").toArray = #["value"]`
--|   * `none.toArray = #[]`
-- total

--| def Option.join.{u_1} {α : Type u_1} (x : Option (Option α)) : Option α
--|   Flattens nested optional values, preserving any value found.
--|
--|   This is analogous to `List.flatten`.
--|
--|   Examples:
--|   * `none.join = none`
--|   * `(some none).join = none`
--|   * `(some (some v)).join = some v`
-- total

--| def Option.sequence.{u, u_1} {m : Type u → Type u_1} [Applicative m] {α : Type u} :
--|    Option (m α) → m (Option α)
--|   Converts an optional monadic computation into a monadic computation of an optional value.
--|
--|   This function only requires `m` to be an applicative functor.
--|
--|   Example:
--|   ```lean example
--|   #eval show IO (Option String) from
--|   …
-- total

--| def Option.elimM.{u_1, u_2} {m : Type u_1 → Type u_2} {α β : Type u_1} [Monad m]
--|    (x : m (Option α)) (y : m β) (z : α → m β) : m β
--|   A monadic case analysis function for `Option`.
--|
--|   Given a fallback computation for `none` and a monadic operation to apply to the contents of
--|   `some`, `Option.elimM` checks which constructor a given `Option` consists of, and uses the
--|   appropriate argument.
--|
--|   `Option.elimM` can also be seen as a combination of `Option.mapM` and `Option.getDM`. It is a
--|   monadic analogue of `Option.elim`.
-- total

--| def Option.getDM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Pure m]
--|    (x : Option α) (y : m α) : m α
--|   Gets the value in an option, monadically computing a default value on `none`.
--|
--|   This is the monadic analogue of `Option.getD`.
-- total

--| def Option.min.{u_1} {α : Type u_1} [Min α] : Option α → Option α → Option α
--|   The minimum of two optional values, with `none` treated as the least element. This function is
--|   usually accessed through the `Min (Option α)` instance, rather than directly.
--|
--|   Prior to `nightly-2025-02-27`, `none` was treated as the greatest element, so `min none (some
--|   x) = min (some x) none = some x`.
--|
--|   Examples:
--|   …
-- total

--| instance Option.instMin.{u_1} {α : Type u_1} [Min α] : Min (Option α)

--| def Option.max.{u_1} {α : Type u_1} [Max α] : Option α → Option α → Option α
--|   The maximum of two optional values.
--|
--|   This function is usually accessed through the `Max (Option α)` instance, rather than directly.
--|
--|   Examples:
--|   * `Option.max (some 2) (some 5) = some 5`
--|   * `Option.max (some 5) (some 2) = some 5`
--|   …
-- total

--| instance Option.instMax.{u_1} {α : Type u_1} [Max α] : Max (Option α)

--| instance instLTOption.{u_1} {α : Type u_1} [LT α] : LT (Option α)

--| instance instLEOption.{u_1} {α : Type u_1} [LE α] : LE (Option α)

--| instance instFunctorOption.{u_1} : Functor Option

--| instance instMonadOption.{u_1} : Monad Option

--| instance instAlternativeOption.{u_1} : Alternative Option

--| def liftOption.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Alternative m] :
--|    Option α → m α
-- total

--| def Option.tryCatch.{u_1} {α : Type u_1} (x : Option α) (handle : Unit → Option α) :
--|    Option α
--|   Recover from failing `Option` computations with a handler function.
--|
--|   This function is usually accessed through the `MonadExceptOf Unit Option` instance.
--|
--|   Examples:
--|   * `Option.tryCatch none (fun () => some "handled") = some "handled"`
--|   * `Option.tryCatch (some "succeeded") (fun () => some "handled") = some "succeeded"`
-- total

--| instance instMonadExceptOfUnitOption.{u_1} : MonadExceptOf Unit Option

/-! ## Tags of operations not declared in this module -/
