module

public import Init.Core
import all Init.Core
public import WellDefined
public import WellDefinedMathlib.Init.Prelude

/-!
# Well-definedness tags for `Init.Core`

Mirror of `Init.Core` (see `scripts/mirror.py`). The imports and the `--|` lines (a checklist of
the declarations of `Init.Core`) are generated; everything else is edited by hand. A tag goes below
the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def instBEqOption.beq.{u_1} {α✝ : Type u_1} [BEq α✝] : Option α✝ → Option α✝ → Bool
-- total

--| instance instBEqOption.{u_1} {α✝ : Type u_1} [BEq α✝] : BEq (Option α✝)

--| def inline.{u} {α : Sort u} (a : α) : α
--|   `inline (f x)` is an indication to the compiler to inline the definition of `f` at the
--|   application site itself (by comparison to the `@[inline]` attribute, which applies to all
--|   applications of the function).
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def eagerReduce.{u} {α : Sort u} (a : α) : α
--|   A helper gadget for instructing the kernel to eagerly reduce terms.
--|
--|   When the gadget wraps the argument of an application, then when checking that the expected and
--|   inferred type of the argument match, the kernel will evaluate terms more eagerly. It is often
--|   used to wrap `Eq.refl true` proof terms as `eagerReduce (Eq.refl true)` when using proof by
--|   reflection. As an example, consider the theorem:
--|   ```
--|   …
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def flip.{u, v, w} {α : Sort u} {β : Sort v} {φ : Sort w} (f : α → β → φ) : β → α → φ
--|   `flip f a b` is `f b a`. It is useful for "point-free" programming, since it can sometimes be
--|   used to avoid introducing variables. For example, `(·<·)` is the less-than relation, and `flip
--|   (·<·)` is the greater-than relation.
-- total

--| def Empty.elim.{u} {C : Sort u} : Empty → C
--|   `Empty.elim : Empty → C` says that a value of any type can be constructed from `Empty`. This
--|   can be thought of as a compiler-checked assertion that a code path is unreachable.
-- total

--| def PEmpty.elim.{u_1, u_2} {C : Sort u_1} : PEmpty → C
--|   `PEmpty.elim : Empty → C` says that a value of any type can be constructed from `PEmpty`. This
--|   can be thought of as a compiler-checked assertion that a code path is unreachable.
-- total

--| def Thunk.pure.{u_1} {α : Type u_1} (a : α) : Thunk α
--|   Stores an already-computed value in a thunk.
--|
--|   Because the value has already been computed, there is no laziness.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Thunk.get.{u_1} {α : Type u_1} (x : Thunk α) : α
--|   Gets the thunk's value. If the value is cached, it is returned in constant time; if not, it is
--|   computed.
--|
--|   Computed values are cached, so the value is not recomputed.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Thunk.fnImpl.{u_1} {α : Type u_1} (x : Thunk α) : Unit → α
--|   Implementation detail.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Thunk.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (x : Thunk α) : Thunk β
--|   Constructs a new thunk that forces `x` and then applies `x` to the result. Upon forcing, the
--|   result of `f` is cached and the reference to the thunk `x` is dropped.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Thunk.bind.{u_1, u_2} {α : Type u_1} {β : Type u_2} (x : Thunk α) (f : α → Thunk β) :
--|    Thunk β
--|   Constructs a new thunk that applies `f` to the result of `x` when forced.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| instance thunkCoe.{u_1} {α : Type u_1} : CoeTail α (Thunk α)

--| def PSum.inhabitedLeft.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} [Inhabited α] :
--|    Inhabited (α ⊕' β)
--|   If the left type in a sum is inhabited then the sum is inhabited.
--|
--|   This is not an instance to avoid non-canonical instances when both the left and right types
--|   are inhabited.
-- total

--| def PSum.inhabitedRight.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} [Inhabited β] :
--|    Inhabited (α ⊕' β)
--|   If the right type in a sum is inhabited then the sum is inhabited.
--|
--|   This is not an instance to avoid non-canonical instances when both the left and right types
--|   are inhabited.
-- total

--| abbrev Superset.{u_1} {α : Type u_1} [HasSubset α] (a b : α) : Prop
--|   Superset relation: `a ⊇ b`
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `⊇` in identifiers is `superset` (prefer `⊆` over `⊇`).
-- total

--| abbrev SSuperset.{u_1} {α : Type u_1} [HasSSubset α] (a b : α) : Prop
--|   Strict superset relation: `a ⊃ b`
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `⊃` in identifiers is `ssuperset` (prefer `⊂` over `⊃`).
-- total

--| abbrev Task.Priority : Type
--|   Task priority.
--|
--|   Tasks with higher priority will always be scheduled before tasks with lower priority. Tasks
--|   with a priority greater than `Task.Priority.max` are scheduled on dedicated threads.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Task.Priority.default : Task.Priority
--|   The default priority for spawned tasks, also the lowest priority: `0`.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Task.Priority.max : Task.Priority
--|   The highest regular priority for spawned tasks: `8`.
--|
--|   Spawning a task with a priority higher than `Task.Priority.max` is not an error but will spawn
--|   a dedicated worker for the task. This is indicated using `Task.Priority.dedicated`. Regular
--|   priority tasks are placed in a thread pool and worked on according to their priority order.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Task.Priority.dedicated : Task.Priority
--|   Indicates that a task should be scheduled on a dedicated thread.
--|
--|   Any priority higher than `Task.Priority.max` will result in the task being scheduled
--|   immediately on a dedicated thread. This is particularly useful for long-running and/or
--|   I/O-bound tasks since Lean will, by default, allocate no more non-dedicated workers than the
--|   number of cores to reduce context switches.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Task.spawn.{u} {α : Type u} (fn : Unit → α)
--|    (prio : Task.Priority := Task.Priority.default) : Task α
--|   `spawn fn : Task α` constructs and immediately launches a new task for evaluating the function
--|   `fn () : α` asynchronously.
--|
--|   `prio`, if provided, is the priority of the task.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Task.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (x : Task α)
--|    (prio : Task.Priority := Task.Priority.default) (sync : Bool := false) : Task β
--|   `map f x` maps function `f` over the task `x`: that is, it constructs (and immediately
--|   launches) a new task which will wait for the value of `x` to be available and then calls `f`
--|   on the result.
--|
--|   `prio`, if provided, is the priority of the task. If `sync` is set to true, `f` is executed on
--|   the current thread if `x` has already finished and otherwise on the thread that `x` finished
--|   on. `prio` is ignored in this case. This should only be done when executing `f` is cheap and
--|   non-blocking.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def Task.bind.{u_1, u_2} {α : Type u_1} {β : Type u_2} (x : Task α) (f : α → Task β)
--|    (prio : Task.Priority := Task.Priority.default) (sync : Bool := false) : Task β
--|   `bind x f` does a monad "bind" operation on the task `x` with function `f`: that is, it
--|   constructs (and immediately launches) a new task which will wait for the value of `x` to be
--|   available and then calls `f` on the result, resulting in a new task which is then run for a
--|   result.
--|
--|   `prio`, if provided, is the priority of the task. If `sync` is set to true, `f` is executed on
--|   the current thread if `x` has already finished and otherwise on the thread that `x` finished
--|   …
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def strictOr (b₁ b₂ : Bool) : Bool
--|   `strictOr` is the same as `or`, but it does not use short-circuit evaluation semantics: both
--|   sides are evaluated, even if the first value is `true`.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def strictAnd (b₁ b₂ : Bool) : Bool
--|   `strictAnd` is the same as `and`, but it does not use short-circuit evaluation semantics: both
--|   sides are evaluated, even if the first value is `false`.
-- skip: runtime (tasks, thunks, compiler gadgets)

--| def bne.{u} {α : Type u} [BEq α] (a b : α) : Bool
--|   `x != y` is boolean not-equal. It is the negation of `x == y` which is supplied by the `BEq`
--|   typeclass.
--|
--|   Unlike `x ≠ y` (which is notation for `Ne x y`), this is `Bool` valued instead of `Prop`
--|   valued. It is mainly intended for programming applications.
--|
--|
--|   …
-- total

--| def instDecidableEqOfLawfulBEq.{u_1} {α : Type u_1} [BEq α] [LawfulBEq α] : DecidableEq α
--|   Non-instance for `DecidableEq` from `LawfulBEq`. To use this, add `attribute [local instance
--|   5] instDecidableEqOfLawfulBEq` at the top of a file.
-- total

--| def Eq.mp.{u} {α β : Sort u} (h : α = β) (a : α) : β
--|   If `h : α = β` is a proof of type equality, then `h.mp : α → β` is the induced "cast"
--|   operation, mapping elements of `α` to elements of `β`.
--|
--|   You can prove theorems about the resulting element by induction on `h`, since `rfl.mp` is
--|   definitionally the identity function.
-- total

--| def Eq.mpr.{u} {α β : Sort u} (h : α = β) (b : β) : α
--|   If `h : α = β` is a proof of type equality, then `h.mpr : β → α` is the induced "cast"
--|   operation in the reverse direction, mapping elements of `β` to elements of `α`.
--|
--|   You can prove theorems about the resulting element by induction on `h`, since `rfl.mpr` is
--|   definitionally the identity function.
-- total

--| def Ne.{u} {α : Sort u} (a b : α) : Prop
--|   `a ≠ b`, or `Ne a b` is defined as `¬ (a = b)` or `a = b → False`, and asserts that `a` and
--|   `b` are not equal.
--|
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `≠` in identifiers is `ne`.
-- total

--| def HEq.ndrec.{u1, u2} {α : Sort u2} {a : α} {motive : {β : Sort u2} → β → Sort u1}
--|    (m : motive a) {β : Sort u2} {b : β} (h : a ≍ b) : motive b
--|   Non-dependent recursor for `HEq`
-- total

--| def HEq.ndrecOn.{u1, u2} {α : Sort u2} {a : α} {motive : {β : Sort u2} → β → Sort u1}
--|    {β : Sort u2} {b : β} (h : a ≍ b) (m : motive a) : motive b
--|   `HEq.ndrec` variant
-- total

--| def HEq.homo_ndrec.{u1, u2} {α : Sort u2} {a : α} {motive : α → Sort u1} (m : motive a)
--|    {b : α} (h : a ≍ b) : motive b
--|   `HEq.ndrec` specialized to homogeneous heterogeneous equality
-- total

--| def HEq.homo_ndrec_symm.{u1, u2} {α : Sort u2} {a : α} {motive : α → Sort u1}
--|    (m : motive a) {b : α} (h : b ≍ a) : motive b
--|   `HEq.ndrec` specialized to homogeneous heterogeneous equality, symmetric variant
-- total

--| def HEq.elim.{u, v} {α : Sort u} {a : α} {p : α → Sort v} {b : α} (h₁ : a ≍ b)
--|    (h₂ : p a) : p b
--|   `HEq.ndrec` variant
-- total

--| instance instTransIff : Trans Iff Iff Iff

--| def toBoolUsing {p : Prop} (d : Decidable p) : Bool
--|   Similar to `decide`, but uses an explicit instance
-- total

--| def Decidable.byCases.{u} {p : Prop} {q : Sort u} [dec : Decidable p] (h1 : p → q)
--|    (h2 : ¬p → q) : q
--|   Construct a `q` if some proposition `p` is decidable, and both the truth and falsity of `p`
--|   are sufficient to construct a `q`.
--|
--|   This is a synonym for `dite`, the dependent if-then-else operator.
-- total

--| abbrev decidable_of_decidable_of_iff {p q : Prop} [dp : Decidable p] (h : p ↔ q) :
--|    Decidable q
--|   Transfer a decidability proof across an equivalence of propositions.
-- total

--| abbrev decidable_of_decidable_of_eq {p q : Prop} [Decidable p] (h : p = q) : Decidable q
--|   Transfer a decidability proof across an equality of propositions.
-- total

--| def iteInduction.{u_1, u_2} {α : Sort u_1} {c : Prop} [inst : Decidable c]
--|    {motive : α → Sort u_2} {t e : α} (hpos : c → motive t) (hneg : ¬c → motive e) :
--|    motive (if c then t else e)
--|   Split an if-then-else into cases. The `split` tactic is generally easier to use than this
--|   theorem.
-- total

--| abbrev noConfusionTypeEnum.{u, w} {α : Sort u} (f : α → Nat) (P : Sort w) (x y : α) : Sort w
--|   Auxiliary definition for generating compact `noConfusion` for enumeration types
-- total

--| abbrev noConfusionEnum.{u, w} {α : Sort u} (f : α → Nat) {P : Sort w} {x y : α} (h : x = y) :
--|    noConfusionTypeEnum f P x y
--|   Auxiliary definition for generating compact `noConfusion` for enumeration types
-- total

--| def emptyRelation.{u} {α : Sort u} : α → α → Prop
--|   The empty relation is the relation on `α` which is always `False`.
-- total

--| def Subrelation.{u} {α : Sort u} (q r : α → α → Prop) : Prop
--|   `Subrelation q r` means that `q ⊆ r` or `∀ x y, q x y → r x y`. It is the analogue of the
--|   subset relation on relations.
-- total

--| def InvImage.{u, v} {α : Sort u} {β : Sort v} (r : β → β → Prop) (f : α → β) :
--|    α → α → Prop
--|   The inverse image of `r : β → β → Prop` by a function `α → β` is the relation `s : α → α →
--|   Prop` defined by `s a b = r (f a) (f b)`.
-- total

--| instance Subtype.instBEq.{u} {α : Type u} {p : α → Prop} [BEq α] : BEq { x // p x }

--| def Sum.inhabitedLeft.{u, v} {α : Type u} {β : Type v} [Inhabited α] : Inhabited (α ⊕ β)
--|   If the left type in a sum is inhabited then the sum is inhabited.
--|
--|   This is not an instance to avoid non-canonical instances when both the left and right types
--|   are inhabited.
-- total

--| def Sum.inhabitedRight.{u, v} {α : Type u} {β : Type v} [Inhabited β] : Inhabited (α ⊕ β)
--|   If the right type in a sum is inhabited then the sum is inhabited.
--|
--|   This is not an instance to avoid non-canonical instances when both the left and right types
--|   are inhabited.
-- total

--| def instDecidableEqSum.decEq.{u_1, u_2} {α✝ : Type u_1} {β✝ : Type u_2} [DecidableEq α✝]
--|    [DecidableEq β✝] (x✝ x✝¹ : α✝ ⊕ β✝) : Decidable (x✝ = x✝¹)
-- total

--| instance instBEqProd.{u_1, u_2} {α : Type u_1} {β : Type u_2} [BEq α] [BEq β] : BEq (α × β)

--| def Prod.lexLt.{u_1, u_2} {α : Type u_1} {β : Type u_2} [LT α] [LT β] (s t : α × β) : Prop
--|   Lexicographical order for products.
--|
--|   Two pairs are lexicographically ordered if their first elements are ordered or if their first
--|   elements are equal and their second elements are ordered.
-- total

--| def Prod.map.{u₁, u₂, v₁, v₂} {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁} {β₂ : Type v₂}
--|    (f : α₁ → α₂) (g : β₁ → β₂) : α₁ × β₁ → α₂ × β₂
--|   Transforms a pair by applying functions to both elements.
--|
--|   Examples:
--|   * `(1, 2).map (· + 1) (· * 3) = (2, 6)`
--|   * `(1, 2).map toString (· * 3) = ("1", 6)`
-- total

--| instance instHasEquivOfSetoid.{u} {α : Sort u} [Setoid α] : HasEquiv α

--| def Not.elim.{u_1} {a : Prop} {α : Sort u_1} (H1 : ¬a) (H2 : a) : α
--|   *Ex falso* for negation: from `¬a` and `a` anything follows. This is the same as `absurd` with
--|   the arguments flipped, but it is in the `Not` namespace so that projection notation can be
--|   used.
-- total

--| abbrev And.elim.{u_1} {a b : Prop} {α : Sort u_1} (f : a → b → α) (h : a ∧ b) : α
--|   Non-dependent eliminator for `And`.
-- total

--| def Iff.elim.{u_1} {a b : Prop} {α : Sort u_1} (f : (a → b) → (b → a) → α) (h : a ↔ b) : α
--|   Non-dependent eliminator for `Iff`.
-- total

--| def Quot.indep.{u, v} {α : Sort u} {r : α → α → Prop} {motive : Quot r → Sort v}
--|    (f : (a : α) → motive (Quot.mk r a)) (a : α) : PSigma motive
--|   Auxiliary definition for `Quot.rec`.
-- total

--| abbrev Quot.rec.{u, v} {α : Sort u} {r : α → α → Prop} {motive : Quot r → Sort v}
--|    (f : (a : α) → motive (Quot.mk r a)) (h : ∀ (a b : α) (p : r a b), ⋯ ▸ f a = f b)
--|    (q : Quot r) : motive q
--|   A dependent recursion principle for `Quot`. It is analogous to the [recursor](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=recursors) for
--|   a structure, and can be used when the resulting type is not necessarily a proposition.
--|
--|   While it is very general, this recursor can be tricky to use. The following simpler
--|   alternatives may be easier to use:
--|   * `Quot.lift` is useful for defining non-dependent functions.
--|   …
-- total

--| abbrev Quot.recOn.{u, v} {α : Sort u} {r : α → α → Prop} {motive : Quot r → Sort v}
--|    (q : Quot r) (f : (a : α) → motive (Quot.mk r a))
--|    (h : ∀ (a b : α) (p : r a b), ⋯ ▸ f a = f b) : motive q
--|   A dependent recursion principle for `Quot` that takes the quotient first. It is analogous to
--|   the [recursor](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=recursors) for
--|   a structure, and can be used when the resulting type is not necessarily a proposition.
--|
--|   While it is very general, this recursor can be tricky to use. The following simpler
--|   alternatives may be easier to use:
--|   …
-- total

--| abbrev Quot.recOnSubsingleton.{u, v} {α : Sort u} {r : α → α → Prop}
--|    {motive : Quot r → Sort v} [h : ∀ (a : α), Subsingleton (motive (Quot.mk r a))]
--|    (q : Quot r) (f : (a : α) → motive (Quot.mk r a)) : motive q
--|   An alternative induction principle for quotients that can be used when the target type is a
--|   subsingleton, in which all elements are equal.
--|
--|   In these cases, the proof that the function respects the quotient's relation is trivial, so
--|   any function can be lifted.
--|
--|   `Quot.rec` does not assume that the type is a subsingleton.
-- total

--| abbrev Quot.hrecOn.{u, v} {α : Sort u} {r : α → α → Prop} {motive : Quot r → Sort v}
--|    (q : Quot r) (f : (a : α) → motive (Quot.mk r a))
--|    (c : ∀ (a b : α), r a b → f a ≍ f b) : motive q
--|   A dependent recursion principle for `Quot` that uses [heterogeneous equality](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=HEq), analogous
--|   to a [recursor](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=recursors) for
--|   a structure.
--|
--|   `Quot.recOn` is a version of this recursor that uses `Eq` instead of `HEq`.
-- total

--| def Quotient.{u} {α : Sort u} (s : Setoid α) : Sort u
--|   Quotient types coarsen the propositional equality for a type so that terms related by some
--|   equivalence relation are considered equal. The equivalence relation is given by an instance of
--|   `Setoid`.
--|
--|   Set-theoretically, `Quotient s` can seen as the set of equivalence classes of `α` modulo the
--|   `Setoid` instance's relation `s.r`. Functions from `Quotient s` must prove that they respect
--|   `s.r`: to define a function `f : Quotient s → β`, it is necessary to provide `f' : α → β` and
--|   …
-- total

--| def Quotient.mk.{u} {α : Sort u} (s : Setoid α) (a : α) : Quotient s
--|   Places an element of a type into the quotient that equates terms according to an equivalence
--|   relation.
--|
--|   The setoid instance is provided explicitly. `Quotient.mk'` uses instance synthesis instead.
--|
--|   Given `v : α`, `Quotient.mk s v : Quotient s` is like `v`, except all observations of `v`'s
--|   value must respect `s.r`. `Quotient.lift` allows values in a quotient to be mapped to other
--|   types, so long as the mapping respects `s.r`.
-- total

--| def Quotient.mk'.{u} {α : Sort u} [s : Setoid α] (a : α) : Quotient s
--|   Places an element of a type into the quotient that equates terms according to an equivalence
--|   relation.
--|
--|   The equivalence relation is found by synthesizing a `Setoid` instance. `Quotient.mk` instead
--|   expects the instance to be provided explicitly.
--|
--|   Given `v : α`, `Quotient.mk' v : Quotient s` is like `v`, except all observations of `v`'s
--|   …
-- total

--| abbrev Quotient.lift.{u, v} {α : Sort u} {β : Sort v} {s : Setoid α} (f : α → β) :
--|    (∀ (a b : α), a ≈ b → f a = f b) → Quotient s → β
--|   Lifts a function from an underlying type to a function on a quotient, requiring that it
--|   respects the quotient's equivalence relation.
--|
--|   Given `s : Setoid α` and a quotient `Quotient s`, applying a function `f : α → β` requires a
--|   proof `h` that `f` respects the equivalence relation `s.r`. In this case, the function
--|   `Quotient.lift f h : Quotient s → β` computes the same values as `f`.
--|
--|   …
-- total

--| abbrev Quotient.liftOn.{u, v} {α : Sort u} {β : Sort v} {s : Setoid α} (q : Quotient s)
--|    (f : α → β) (c : ∀ (a b : α), a ≈ b → f a = f b) : β
--|   Lifts a function from an underlying type to a function on a quotient, requiring that it
--|   respects the quotient's equivalence relation.
--|
--|   Given `s : Setoid α` and a quotient value `q : Quotient s`, applying a function `f : α → β`
--|   requires a proof `c` that `f` respects the equivalence relation `s.r`. In this case, the term
--|   `Quotient.liftOn q f h : β` reduces to the result of applying `f` to the underlying `α` value.
--|
--|   …
-- total

--| def Quotient.rec.{u, v} {α : Sort u} {s : Setoid α} {motive : Quotient s → Sort v}
--|    (f : (a : α) → motive (Quotient.mk s a))
--|    (h : ∀ (a b : α) (p : a ≈ b), ⋯ ▸ f a = f b) (q : Quotient s) : motive q
--|   A dependent recursion principle for `Quotient`. It is analogous to the
--|   [recursor](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=recursors) for
--|   a structure, and can be used when the resulting type is not necessarily a proposition.
--|
--|   While it is very general, this recursor can be tricky to use. The following simpler
--|   alternatives may be easier to use:
--|   …
-- total

--| abbrev Quotient.recOn.{u, v} {α : Sort u} {s : Setoid α} {motive : Quotient s → Sort v}
--|    (q : Quotient s) (f : (a : α) → motive (Quotient.mk s a))
--|    (h : ∀ (a b : α) (p : a ≈ b), ⋯ ▸ f a = f b) : motive q
--|   A dependent recursion principle for `Quotient`. It is analogous to the
--|   [recursor](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=recursors) for
--|   a structure, and can be used when the resulting type is not necessarily a proposition.
--|
--|   While it is very general, this recursor can be tricky to use. The following simpler
--|   alternatives may be easier to use:
--|   …
-- total

--| abbrev Quotient.recOnSubsingleton.{u, v} {α : Sort u} {s : Setoid α}
--|    {motive : Quotient s → Sort v}
--|    [h : ∀ (a : α), Subsingleton (motive (Quotient.mk s a))] (q : Quotient s)
--|    (f : (a : α) → motive (Quotient.mk s a)) : motive q
--|   An alternative recursion or induction principle for quotients that can be used when the target
--|   type is a subsingleton, in which all elements are equal.
--|
--|   In these cases, the proof that the function respects the quotient's equivalence relation is
--|   trivial, so any function can be lifted.
--|
--|   `Quotient.rec` does not assume that the target type is a subsingleton.
-- total

--| abbrev Quotient.hrecOn.{u, v} {α : Sort u} {s : Setoid α} {motive : Quotient s → Sort v}
--|    (q : Quotient s) (f : (a : α) → motive (Quotient.mk s a))
--|    (c : ∀ (a b : α), a ≈ b → f a ≍ f b) : motive q
--|   A dependent recursion principle for `Quotient` that uses [heterogeneous
--|   equality](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=HEq), analogous
--|   to a [recursor](https://lean-
--|   lang.org/doc/reference/4.35.0-rc2/find/?domain=Verso.Genre.Manual.section&name=recursors) for
--|   a structure.
--|
--|   `Quotient.recOn` is a version of this recursor that uses `Eq` instead of `HEq`.
-- total

--| abbrev Quotient.lift₂.{uA, uB, uC} {α : Sort uA} {β : Sort uB} {φ : Sort uC} {s₁ : Setoid α}
--|    {s₂ : Setoid β} (f : α → β → φ)
--|    (c : ∀ (a₁ : α) (b₁ : β) (a₂ : α) (b₂ : β), a₁ ≈ a₂ → b₁ ≈ b₂ → f a₁ b₁ = f a₂ b₂)
--|    (q₁ : Quotient s₁) (q₂ : Quotient s₂) : φ
--|   Lifts a binary function from the underlying types to a binary function on quotients. The
--|   function must respect both quotients' equivalence relations.
--|
--|   `Quotient.lift` is a version of this operation for unary functions. `Quotient.liftOn₂` is a
--|   version that take the quotient parameters first.
-- total

--| abbrev Quotient.liftOn₂.{uA, uB, uC} {α : Sort uA} {β : Sort uB} {φ : Sort uC}
--|    {s₁ : Setoid α} {s₂ : Setoid β} (q₁ : Quotient s₁) (q₂ : Quotient s₂)
--|    (f : α → β → φ)
--|    (c : ∀ (a₁ : α) (b₁ : β) (a₂ : α) (b₂ : β), a₁ ≈ a₂ → b₁ ≈ b₂ → f a₁ b₁ = f a₂ b₂) :
--|    φ
--|   Lifts a binary function from the underlying types to a binary function on quotients. The
--|   function must respect both quotients' equivalence relations.
--|
--|   `Quotient.liftOn` is a version of this operation for unary functions. `Quotient.lift₂` is a
--|   version that take the quotient parameters last.
-- total

--| abbrev Quotient.recOnSubsingleton₂.{uA, uB, uC} {α : Sort uA} {β : Sort uB} {s₁ : Setoid α}
--|    {s₂ : Setoid β} {motive : Quotient s₁ → Quotient s₂ → Sort uC}
--|    [s : ∀ (a : α) (b : β), Subsingleton (motive (Quotient.mk s₁ a) (Quotient.mk s₂ b))]
--|    (q₁ : Quotient s₁) (q₂ : Quotient s₂)
--|    (g : (a : α) → (b : β) → motive (Quotient.mk s₁ a) (Quotient.mk s₂ b)) :
--|    motive q₁ q₂
--|   An alternative induction or recursion operator for defining binary operations on quotients
--|   that can be used when the target type is a subsingleton.
--|
--|   In these cases, the proof that the function respects the quotient's equivalence relation is
--|   trivial, so any function can be lifted.
-- total

--| abbrev Quot.pliftOn.{u, u_1} {β : Sort u_1} {α : Sort u} {r : α → α → Prop} (q : Quot r)
--|    (f : (a : α) → q = Quot.mk r a → β)
--|    (h :
--|      ∀ (a b : α) (h : q = Quot.mk r a) (h' : q = Quot.mk r b),
--|        r a b → f a h = f b h') :
--|    β
--|   Like `Quot.liftOn q f h` but allows `f a` to "know" that `q = Quot.mk r a`.
-- total

--| abbrev Quotient.pliftOn.{u, u_1} {β : Sort u_1} {α : Sort u} {s : Setoid α} (q : Quotient s)
--|    (f : (a : α) → q = Quotient.mk s a → β)
--|    (h :
--|      ∀ (a b : α) (h : q = Quotient.mk s a) (h' : q = Quotient.mk s b),
--|        a ≈ b → f a h = f b h') :
--|    β
--|   Like `Quotient.liftOn q f h` but allows `f a` to "know" that `q = Quotient.mk s a`.
-- total

--| def Setoid.trivial.{u} (α : Sort u) : Setoid α
--|   Always-true relation as a `Setoid`.
-- total

--| def Squash.{u} (α : Sort u) : Sort u
--|   The quotient of `α` by the universal relation. The elements of `Squash α` are those of `α`,
--|   but all of them are equal and cannot be distinguished.
--|
--|   `Squash α` is a `Subsingleton`: it is empty if `α` is empty, otherwise it has just one
--|   element. It is the “universal `Subsingleton`” mapped from `α`.
--|
--|   `Nonempty α` also has these properties. It is a proposition, which means that its elements
--|   …
-- total

--| def Squash.mk.{u} {α : Sort u} (x : α) : Squash α
--|   Places a value into its squash type, in which it cannot be distinguished from any other.
-- total

--| def Squash.lift.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} [Subsingleton β] (s : Squash α)
--|    (f : α → β) : β
--|   Extracts a squashed value into any subsingleton type.
--|
--|   If `β` is a subsingleton, a function `α → β` cannot distinguish between elements of `α` and
--|   thus automatically respects the universal relation that `Squash` quotients with.
-- total

/-! ## Tags of operations not declared in this module -/
