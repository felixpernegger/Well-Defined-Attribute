import Init.Data.Option.Attach
import WellDefinedOld
import WellDefinedMathlib.Init.Data.Fin.Lemmas
import WellDefinedMathlib.Init.Data.Function
import WellDefinedMathlib.Init.Data.Option.Lemmas

/-!
# Well-definedness tags for `Init.Data.Option.Attach`

Mirror of `Init.Data.Option.Attach` (see `old/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Init.Data.Option.Attach`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def Option.attachWith.{u_1} {α : Type u_1} (xs : Option α) (P : α → Prop)
--|    (H : ∀ (x : α), xs = some x → P x) : Option { x // P x }
--|   “Attaches” a proof that some predicate holds for an optional value, if present, returning a
--|   subtype that expresses this fact.
--|
--|   This function is primarily used to implement `Option.attach`, which allows definitions by
--|   well-founded recursion that use iteration operators (such as `Option.map`) to prove that an
--|   optional value drawn from a parameter is smaller than the parameter. This allows the well-
--|   founded recursion mechanism to prove that the function terminates.
-- total

--| def Option.attach.{u_1} {α : Type u_1} (xs : Option α) : Option { x // xs = some x }
--|   “Attaches” a proof that an optional value, if present, is indeed this value, returning a
--|   subtype that expresses this fact.
--|
--|   This function is primarily used to allow definitions by well-founded recursion that use
--|   iteration operators (such as `Option.map`) to prove that an optional value drawn from a
--|   parameter is smaller than the parameter. This allows the well-founded recursion mechanism to
--|   prove that the function terminates.
-- total

--| def Option.unattach.{u_1} {α : Type u_1} {p : α → Prop} (o : Option { x // p x }) :
--|    Option α
--|   Remove an attached proof that the value in an `Option` is indeed that value.
--|
--|   This function is usually inserted automatically by Lean, rather than explicitly in code. It is
--|   introduced as an intermediate step during the elaboration of definitions by well-founded
--|   recursion.
--|
--|   If this function is encountered in a proof state, the right approach is usually the tactic
--|   …
-- total

--| instance Option.instMonadAttach.{u_1} : MonadAttach Option

/-! ## Tags of operations not declared in this module -/
