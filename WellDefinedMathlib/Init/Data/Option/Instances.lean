module

public import Init.Data.Option.Instances
import all Init.Data.Option.Instances
public import WellDefined
public import WellDefinedMathlib.Init.Data.Option.Basic

/-!
# Well-definedness tags for `Init.Data.Option.Instances`

Mirror of `Init.Data.Option.Instances` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Init.Data.Option.Instances`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Option.instMembership.{u_1} {α : Type u_1} : Membership α (Option α)

--| def Option.pbind.{u_1, u_2} {α : Type u_1} {β : Type u_2} (o : Option α)
--|    (f : (a : α) → o = some a → Option β) : Option β
--|   Given an optional value and a function that can be applied when the value is `some`, returns
--|   the result of applying the function if this is possible.
--|
--|   The function `f` is _partial_ because it is only defined for the values `a : α` such that `o =
--|   some a`. This restriction allows the function to use the fact that it can only be called when
--|   `o` is not `none`: it can relate its argument to the optional value `o`. Its runtime behavior
--|   is equivalent to that of `Option.bind`.
--|   …
-- total

--| def Option.pmap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {p : α → Prop}
--|    (f : (a : α) → p a → β) (o : Option α) : (∀ (a : α), o = some a → p a) → Option β
--|   Given a function from the elements of `α` that satisfy `p` to `β` and a proof that an optional
--|   value satisfies `p` if it's present, applies the function to the value.
--|
--|   Examples:
--|   ```lean example
--|   def attach (v : Option α) : Option { y : α // v = some y } :=
--|     v.pmap (fun a (h : a ∈ v) => ⟨_, h⟩) (fun _ h => h)
--|   …
-- total

--| def Option.pelim.{u_1, u_2} {α : Type u_1} {β : Sort u_2} (o : Option α) (b : β)
--|    (f : (a : α) → o = some a → β) : β
--|   Given an optional value and a function that can be applied when the value is `some`, returns
--|   the result of applying the function if this is possible, or a fallback value otherwise.
--|
--|   The function `f` is _partial_ because it is only defined for the values `a : α` such that `o =
--|   some a`. This restriction allows the function to use the fact that it can only be called when
--|   `o` is not `none`: it can relate its argument to the optional value `o`. Its runtime behavior
--|   is equivalent to that of `Option.elim`.
--|   …
-- total

--| def Option.pfilter.{u_1} {α : Type u_1} (o : Option α) (p : (a : α) → o = some a → Bool) :
--|    Option α
--|   Partial filter. If `o : Option α`, `p : (a : α) → o = some a → Bool`, then `o.pfilter p` is
--|   the same as `o.filter p` but `p` is passed the proof that `o = some a`.
-- total

--| def Option.forM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3} [Pure m] :
--|    Option α → (α → m PUnit) → m PUnit
--|   Executes a monadic action on an optional value if it is present, or does nothing if there is
--|   no value.
--|
--|   Examples:
--|   ```lean example
--|   #eval ((some 5).forM set : StateM Nat Unit).run 0
--|   ```
--|   …
-- total

--| instance Option.instForMOfMonad.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {α : Type u_3}
--|    [Monad m] : ForM m (Option α) α

--| instance Option.instForIn'InferInstanceMembershipOfMonad.{u_1, u_2, u_3}
--|    {m : Type u_1 → Type u_2} {α : Type u_3} [Monad m] :
--|    ForIn' m (Option α) α inferInstance

/-! ## Tags of operations not declared in this module -/
