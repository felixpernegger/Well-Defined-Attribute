module

public import Init.Prelude
public import WellDefined

/-!
# Well-definedness tags for `Init.Prelude`

Mirror of `Init.Prelude` (see `scripts/mirror.py`). The imports and the `--|` lines (a checklist
of the declarations of `Init.Prelude`) are generated; everything else is edited by hand. A tag goes
below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def id.{u} {α : Sort u} (a : α) : α
--|   The identity function. `id` takes an implicit argument `α : Sort u` (a type in any universe),
--|   and an argument `a : α`, and returns `a`.
--|
--|   Although this may look like a useless function, one application of the identity function is to
--|   explicitly put a type on an expression. If `e` has type `T`, and `T'` is definitionally equal
--|   to `T`, then `@id T' e` typechecks, and Lean knows that this expression has type `T'` rather
--|   than `T`. This can make a difference for typeclass inference, since `T` and `T'` may have
--|   different typeclass instances on them. `show T' from e` is sugar for an `@id T' e` expression.
-- total

--| def Function.comp.{u, v, w} {α : Sort u} {β : Sort v} {δ : Sort w} (f : β → δ)
--|    (g : α → β) : α → δ
--|   Function composition, usually written with the infix operator `∘`. A new function is created
--|   from two existing functions, where one function's output is used as input to the other.
--|
--|   Examples:
--|   * `Function.comp List.reverse (List.drop 2) [3, 2, 4, 1] = [1, 4]`
--|   * `(List.reverse ∘ List.drop 2) [3, 2, 4, 1] = [1, 4]`
--|
--|   …
-- total

--| def Function.const.{u, v} {α : Sort u} (β : Sort v) (a : α) : β → α
--|   The constant function that ignores its argument.
--|
--|   If `a : α`, then `Function.const β a : β → α` is the “constant function with value `a`”. For
--|   all arguments `b : β`, `Function.const β a b = a`. It is often written directly as `fun _ =>
--|   a`.
--|
--|   Examples:
--|   …
-- total

--| abbrev inferInstance.{u} {α : Sort u} [i : α] : α
--|   `inferInstance` synthesizes a value of any target type by typeclass inference. This function
--|   has the same type signature as the identity function, but the square brackets on the `[i : α]`
--|   argument means that it will attempt to construct this argument by typeclass inference. (This
--|   will fail if `α` is not a `class`.) Example:
--|   ```
--|   #check (inferInstance : Inhabited Nat) -- Inhabited Nat
--|
--|   …
-- total

--| abbrev «inferInstanceAs».{u} (α : Sort u) [i : α] : α
--|   `inferInstanceAs α` synthesizes an instance of type `α` and then adjusts it to conform to the
--|   expected type `β`, which must be inferable from context.
--|
--|   Example:
--|   ```
--|   def D := Nat
--|   instance : Inhabited D := inferInstanceAs (Inhabited Nat)
--|   …
-- total

--| abbrev Unit : Type
--|   The canonical type with one element. This element is written `()`.
--|
--|   `Unit` has a number of uses:
--|   * It can be used to model control flow that returns from a function call without providing
--|   other information.
--|   * Monadic actions that return `Unit` have side effects without computing values.
--|   * In polymorphic types, it can be used to indicate that no data is to be stored in a
--|   particular field.
-- total

--| abbrev Unit.unit : Unit
--|   The only element of the unit type.
--|
--|   It can be written as an empty tuple: `()`.
-- total

--| def Not (a : Prop) : Prop
--|   `Not p`, or `¬p`, is the negation of `p`. It is defined to be `p → False`, so if your goal is
--|   `¬p` you can use `intro h` to turn the goal into `h : p ⊢ False`, and if you have `hn : ¬p`
--|   and `h : p` then `hn h : False` and `(hn h).elim` will prove anything. For more information:
--|   [Propositional Logic](https://lean-
--|   lang.org/theorem_proving_in_lean4/propositions_and_proofs.html#propositional-logic)
--|
--|
--|   …
-- total

--| def False.elim.{u} {C : Sort u} (h : False) : C
--|   `False.elim : False → C` says that from `False`, any desired proposition `C` holds. Also known
--|   as ex falso quodlibet (EFQ) or the principle of explosion.
--|
--|   The target type is actually `C : Sort u` which means it works for both propositions and types.
--|   When executed, this acts like an "unreachable" instruction: it is **undefined behavior** to
--|   run, but it will probably print "unreachable code". (You would need to construct a proof of
--|   false to run it anyway, which you can only do using `sorry` or unsound axioms.)
-- total

--| def absurd.{v} {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b
--|   Anything follows from two contradictory hypotheses. Example:
--|   ```
--|   example (hp : p) (hnp : ¬p) : q := absurd hp hnp
--|   ```
--|   For more information: [Propositional Logic](https://lean-
--|   lang.org/theorem_proving_in_lean4/propositions_and_proofs.html#propositional-logic)
-- total

--| def cast.{u} {α β : Sort u} (h : α = β) (a : α) : β
--|   Cast across a type equality. If `h : α = β` is an equality of types, and `a : α`, then `a : β`
--|   will usually not typecheck directly, but this function will allow you to work around this and
--|   embed `a` in type `β` as `cast h a : β`.
--|
--|   It is best to avoid this function if you can, because it is more complicated to reason about
--|   terms containing casts, but if the types don't match up definitionally sometimes there isn't
--|   anything better you can do.
--|   …
-- total

--| abbrev Quot.liftOn.{u, v} {α : Sort u} {β : Sort v} {r : α → α → Prop} (q : Quot r)
--|    (f : α → β) (c : ∀ (a b : α), r a b → f a = f b) : β
--|   Lifts a function from an underlying type to a function on a quotient, requiring that it
--|   respects the quotient's relation.
--|
--|   Given a relation `r : α → α → Prop` and a quotient's value `q : Quot r`, applying a `f : α →
--|   β` requires a proof `c` that `f` respects `r`. In this case, `Quot.liftOn q f h : β` evaluates
--|   to the result of applying `f` to the underlying value in `α` from `q`.
--|
--|   …
-- total

--| def optParam.{u} (α : Sort u) (default : α) : Sort u
--|   Gadget for optional parameter support.
--|
--|   A binder like `(x : α := default)` in a declaration is syntax sugar for `x : optParam α
--|   default`, and triggers the elaborator to attempt to use `default` to supply the argument if it
--|   is not supplied.
-- total

--| def outParam.{u} (α : Sort u) : Sort u
--|   Gadget for marking output parameters in type classes.
--|
--|   For example, the `Membership` class is defined as:
--|   ```
--|   class Membership (α : outParam (Type u)) (γ : Type v)
--|   ```
--|   This means that whenever a typeclass goal of the form `Membership ?α ?γ` comes up, Lean will
--|   …
-- total

--| def semiOutParam.{u} (α : Sort u) : Sort u
--|   Gadget for marking semi output parameters in type classes.
--|
--|   Semi-output parameters influence the order in which arguments to type class instances are
--|   processed.  Lean determines an order where all non-(semi-)output parameters to the instance
--|   argument have to be figured out before attempting to synthesize an argument (that is, they do
--|   not contain assignable metavariables created during TC synthesis). This rules out instances
--|   such as `[Mul β] : Add α` (because `β` could be anything). Marking a parameter as semi-output
--|   …
-- total

--| def namedPattern.{u} {α : Sort u} (x a : α) (h : x = a) : α
--|   Auxiliary declaration used to implement named patterns like `x@h:p`.
-- total

--| def Classical.ofNonempty.{u} {α : Sort u} [Nonempty α] : α
--|   A variation on `Classical.choice` that uses typeclass inference to infer the proof of
--|   `Nonempty α`.
-- An unspecified element, but every element is a legitimate value.
-- total

--| def NonemptyType.{u} : Type (u + 1)
--|   `NonemptyType.{u}` is the type of nonempty types in universe `u`. It is mainly used in
--|   constant declarations where we wish to introduce a type and simultaneously assert that it is
--|   nonempty, but otherwise make the type opaque.
-- total

--| abbrev NonemptyType.type.{u} (type : NonemptyType) : Type u
--|   The underlying type of a `NonemptyType`.
-- total

--| def cond.{u} {α : Sort u} (c : Bool) (x y : α) : α
--|   The conditional function.
--|
--|   `cond c x y` is the same as `if c then x else y`, but optimized for a Boolean condition rather
--|   than a decidable proposition. It can also be written using the notation `bif c then x else y`.
--|
--|   Just like `ite`, `cond` is declared `@[macro_inline]`, which causes applications of `cond` to
--|   be unfolded. As a result, `x` and `y` are not evaluated at runtime until one of them is
--|   selected, and only the selected branch is evaluated.
-- total

--| def Bool.dcond.{u} {α : Sort u} (c : Bool) (x : c = true → α) (y : c = false → α) : α
--|   The dependent conditional function, in which each branch is provided with a local assumption
--|   about the condition's value. This allows the value to be used in proofs as well as for control
--|   flow.
--|
--|   `dcond c (fun h => x) (fun h => y)` is the same as `if h : c then x else y`, but optimized for
--|   a Boolean condition rather than a decidable proposition. Unlike the non-dependent version
--|   `cond`, there is no special notation for `dcond`.
--|   …
-- total

--| def Bool.or (x y : Bool) : Bool
--|   Boolean “or”, also known as disjunction. `or x y` can be written `x || y`.
--|
--|   The corresponding propositional connective is `Or : Prop → Prop → Prop`, written with the `∨`
--|   operator.
--|
--|   The Boolean `or` is a `@[macro_inline]` function in order to give it short-circuiting
--|   evaluation: if `x` is `true` then `y` is not evaluated at runtime.
-- total

--| def Bool.Internal.or (x y : Bool) : Bool
--|   Boolean “or”, also known as disjunction. `or x y` can be written `x || y`.
--|
--|   The corresponding propositional connective is `Or : Prop → Prop → Prop`, written with the `∨`
--|   operator.
--|
--|   The Boolean `or` is a `@[macro_inline]` function in order to give it short-circuiting
--|   evaluation: if `x` is `true` then `y` is not evaluated at runtime.
-- total

--| def Bool.and (x y : Bool) : Bool
--|   Boolean “and”, also known as conjunction. `and x y` can be written `x && y`.
--|
--|   The corresponding propositional connective is `And : Prop → Prop → Prop`, written with the `∧`
--|   operator.
--|
--|   The Boolean `and` is a `@[macro_inline]` function in order to give it short-circuiting
--|   evaluation: if `x` is `false` then `y` is not evaluated at runtime.
--|   …
-- total

--| def Bool.Internal.and (x y : Bool) : Bool
--|   Boolean “and”, also known as conjunction. `and x y` can be written `x && y`.
--|
--|   The corresponding propositional connective is `And : Prop → Prop → Prop`, written with the `∧`
--|   operator.
--|
--|   The Boolean `and` is a `@[macro_inline]` function in order to give it short-circuiting
--|   evaluation: if `x` is `false` then `y` is not evaluated at runtime.
-- total

--| def Bool.not (x : Bool) : Bool
--|   Boolean negation, also known as Boolean complement. `not x` can be written `!x`.
--|
--|   This is a function that maps the value `true` to `false` and the value `false` to `true`. The
--|   propositional connective is `Not : Prop → Prop`.
--|
--|
--|   Conventions for notations in identifiers:
--|   …
-- total

--| def Bool.Internal.not : Bool → Bool
--|   Boolean negation, also known as Boolean complement. `not x` can be written `!x`.
--|
--|   This is a function that maps the value `true` to `false` and the value `false` to `true`. The
--|   propositional connective is `Not : Prop → Prop`.
-- total

--| def Bool.beq (a b : Bool) : Bool
--|   Boolean equality. This should usually be used via the `a == b` notation.
--|
--|   This function returns `true` if the booleans are equal or `false` otherwise. The propositional
--|   connective is `Iff : Prop → Prop → Prop`, written with the `↔` operator.
--|
--|   This function comes with two definitional equalities: `(a == true) = a` and `(a == false) =
--|   !a`.
-- total

--| abbrev Bool.Reflects : Bool → Prop → Prop
--|   Equivalence between a boolean and a proposition.
--|
--|   `b.Reflects p` is propositionally equivalent to `b = true ↔ p` but has the definitional
--|   equalities `true.Reflects p ↔ p` and `false.Reflects p ↔ ¬p`.
-- total

--| abbrev Decidable.isFalse {p : Prop} (h : ¬p) : Decidable p
--|   Proves that `p` is decidable by supplying a proof of `¬p`
-- total

--| abbrev Decidable.isTrue {p : Prop} (h : p) : Decidable p
--|   Proves that `p` is decidable by supplying a proof of `p`
-- total

--| abbrev Decidable.falseTrueCases.{u} {p : Prop} {motive : Decidable p → Sort u}
--|    (isFalse : (h : ¬p) → motive (isFalse h)) (isTrue : (h : p) → motive (isTrue h))
--|    (t : Decidable p) : motive t
--|   The default eliminator for `Decidable`, using `isFalse` and `isTrue`.
-- total

--| abbrev DecidablePred.{u} {α : Sort u} (r : α → Prop) : Sort (max 1 u)
--|   A decidable predicate.
--|
--|   A predicate is decidable if the corresponding proposition is `Decidable` for each possible
--|   argument.
-- total

--| abbrev DecidableRel.{u, v} {α : Sort u} {β : Sort v} (r : α → β → Prop) :
--|    Sort (max (max 1 u) v)
--|   A decidable relation.
--|
--|   A relation is decidable if the corresponding proposition is `Decidable` for all possible
--|   arguments.
-- total

--| abbrev DecidableEq.{u} (α : Sort u) : Sort (max 1 u)
--|   Propositional equality is `Decidable` for all elements of a type.
--|
--|   In other words, an instance of `DecidableEq α` is a means of deciding the proposition `a = b`
--|   is for all `a b : α`.
-- total

--| def decEq.{u} {α : Sort u} [inst : DecidableEq α] (a b : α) : Decidable (a = b)
--|   Checks whether two terms of a type are equal using the type's `DecidableEq` instance.
-- total

--| def Bool.decEq (a b : Bool) : Decidable (a = b)
--|   Decides whether two Booleans are equal.
--|
--|   This function should normally be called via the `DecidableEq Bool` instance that it exists to
--|   support.
-- total

--| instance instBEqOfDecidableEq.{u_1} {α : Type u_1} [DecidableEq α] : BEq α

--| def dite.{u} {α : Sort u} (c : Prop) [h : Decidable c] (t : c → α) (e : ¬c → α) : α
--|   "Dependent" if-then-else, normally written via the notation `if h : c then t(h) else e(h)`, is
--|   sugar for `dite c (fun h => t(h)) (fun h => e(h))`, and it is the same as `if c then t else e`
--|   except that `t` is allowed to depend on a proof `h : c`, and `e` can depend on `h : ¬c`. (Both
--|   branches use the same name for the hypothesis, even though it has different types in the two
--|   cases.)
--|
--|   We use this to be able to communicate the if-then-else condition to the branches. For example,
--|   …
-- total

--| def ite.{u} {α : Sort u} (c : Prop) [h : Decidable c] (t e : α) : α
--|   `if c then t else e` is notation for `ite c t e`, "if-then-else", which decides to return `t`
--|   or `e` depending on whether `c` is true or false. The explicit argument `c : Prop` does not
--|   have any actual computational content, but there is an additional `[Decidable c]` argument
--|   synthesized by typeclass inference which actually determines how to evaluate `c` to true or
--|   false. Write `if h : c then t else e` instead for a "dependent if-then-else" `dite`, which
--|   allows `t`/`e` to use the fact that `c` is true/false.
--|
--|   …
-- total

--| instance instOfNatNat (n : Nat) : OfNat Nat n

--| def GE.ge.{u} {α : Type u} [LE α] (a b : α) : Prop
--|   `a ≥ b` is an abbreviation for `b ≤ a`.
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `≥` in identifiers is `ge`.
-- total

--| def GT.gt.{u} {α : Type u} [LT α] (a b : α) : Prop
--|   `a > b` is an abbreviation for `b < a`.
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `>` in identifiers is `gt`.
-- total

--| abbrev DecidableLT.{u} (α : Type u) [LT α] : Type u
--|   Abbreviation for `DecidableRel (· < · : α → α → Prop)`.
-- total

--| abbrev DecidableLE.{u} (α : Type u) [LE α] : Type u
--|   Abbreviation for `DecidableRel (· ≤ · : α → α → Prop)`.
-- total

--| def maxOfLe.{u_1} {α : Type u_1} [LE α] [DecidableRel LE.le] : Max α
--|   Constructs a `Max` instance from a decidable `≤` operation.
-- total

--| def minOfLe.{u_1} {α : Type u_1} [LE α] [DecidableRel LE.le] : Min α
--|   Constructs a `Min` instance from a decidable `≤` operation.
-- total

--| instance instTransEq.{u, u_1, u_2} {α : Sort u_1} {γ : Sort u_2} (r : α → γ → Sort u) :
--|    Trans Eq r r

--| instance instTransEq_1.{u, u_1, u_2} {α : Sort u_1} {β : Sort u_2} (r : α → β → Sort u) :
--|    Trans r Eq r

--| instance instHAdd.{u_1} {α : Type u_1} [Add α] : HAdd α α α

--| instance instHSub.{u_1} {α : Type u_1} [Sub α] : HSub α α α

--| instance instHMul.{u_1} {α : Type u_1} [Mul α] : HMul α α α

--| instance instHDiv.{u_1} {α : Type u_1} [Div α] : HDiv α α α

--| instance instHMod.{u_1} {α : Type u_1} [Mod α] : HMod α α α

--| instance instHPow.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Pow α β] : HPow α β α

--| instance instPowNat.{u_1} {α : Type u_1} [NatPow α] : Pow α Nat

--| instance instPowOfHomogeneousPow.{u_1} {α : Type u_1} [HomogeneousPow α] : Pow α α

--| instance instHSMul.{u_1, u_2} {α : Type u_1} {β : Type u_2} [SMul α β] : HSMul α β β

--| instance instSMulOfMul.{u} {α : Type u} [Mul α] : SMul α α

--| instance instHAppendOfAppend.{u_1} {α : Type u_1} [Append α] : HAppend α α α

--| instance instHOrElseOfOrElse.{u_1} {α : Type u_1} [OrElse α] : HOrElse α α α

--| instance instHAndThenOfAndThen.{u_1} {α : Type u_1} [AndThen α] : HAndThen α α α

--| instance instHAndOfAndOp.{u_1} {α : Type u_1} [AndOp α] : HAnd α α α

--| instance instHXorOfXorOp.{u_1} {α : Type u_1} [XorOp α] : HXor α α α

--| instance instHOrOfOrOp.{u_1} {α : Type u_1} [OrOp α] : HOr α α α

--| instance instHShiftLeftOfShiftLeft.{u_1} {α : Type u_1} [ShiftLeft α] : HShiftLeft α α α

--| instance instHShiftRightOfShiftRight.{u_1} {α : Type u_1} [ShiftRight α] : HShiftRight α α α

--| def Nat.add : Nat → Nat → Nat
--|   Addition of natural numbers, typically used via the `+` operator.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
-- total

--| instance instAddNat : Add Nat

--| def Nat.mul : Nat → Nat → Nat
--|   Multiplication of natural numbers, usually accessed via the `*` operator.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
-- total

--| instance instMulNat : Mul Nat

--| def Nat.pow (m : Nat) : Nat → Nat
--|   The power operation on natural numbers, usually accessed via the `^` operator.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
-- total

--| instance instNatPowNat : NatPow Nat

--| def Nat.beq : Nat → Nat → Bool
--|   Boolean equality of natural numbers, usually accessed via the `==` operator.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
-- total

--| def Nat.decEq (n m : Nat) : Decidable (n = m)
--|   A decision procedure for equality of natural numbers, usually accessed via the `DecidableEq
--|   Nat` instance.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
--|
--|   Examples:
--|   …
-- total

--| def Nat.ble : Nat → Nat → Bool
--|   The Boolean less-than-or-equal-to comparison on natural numbers.
--|
--|   This function is overridden in both the kernel and the compiler to efficiently evaluate using
--|   the arbitrary-precision arithmetic library. The definition provided here is the logical model.
--|
--|   Examples:
--|   * `Nat.ble 2 5 = true`
--|   …
-- total

--| instance instLENat : LE Nat

--| def Nat.lt (n m : Nat) : Prop
--|   Strict inequality of natural numbers, usually accessed via the `<` operator.
--|
--|   It is defined as `n < m = n + 1 ≤ m`.
-- total

--| instance instLTNat : LT Nat

--| def Nat.pred : Nat → Nat
--|   The predecessor of a natural number is one less than it. The predecessor of `0` is defined to
--|   be `0`.
--|
--|   This definition is overridden in the compiler with an efficient implementation. This
--|   definition is the logical model.
-- Questionable: `Nat.pred 0 = 0` is documented, but `0` has no predecessor.
declare_well_defined (n : Nat) : Nat.pred n if 0 < n

--| instance instMinNat : Min Nat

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

--| instance instSubNat : Sub Nat

--| def Nat.div (x y : Nat) : Nat
--|   Division of natural numbers, discarding the remainder. Division by `0` returns `0`. Usually
--|   accessed via the `/` operator.
--|
--|   This operation is sometimes called “floor division.”
--|
--|   This function is overridden at runtime with an efficient implementation. This definition is
--|   the logical model.
--|   …
-- Tagged in `WellDefinedMathlib.Init.Data.Nat.Div.Basic`, where `∣` is declared.

--| def Nat.div.go (y : Nat) (hy : 0 < y) (fuel x : Nat) (hfuel : x < fuel) : Nat
-- total

--| instance Nat.instDiv : Div Nat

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

--| def Nat.modCore.go (y : Nat) (hy : 0 < y) (fuel x : Nat) (hfuel : x < fuel) : Nat
-- total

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

--| instance Nat.instMod : Mod Nat

--| opaque System.Platform.getNumBits : Unit → { n // n = 32 ∨ n = 64 }
--|   Gets the word size of the current platform. The word size may be 64 or 32 bits.
--|
--|   This function is opaque because there is no guarantee at compile time that the target will
--|   have the same word size as the host. It also helps avoid having type checking be architecture-
--|   dependent.
--|
--|   Lean only works on 64 and 32 bit systems. This fact is visible in the return type.
-- skip: platform

--| def System.Platform.numBits : Nat
--|   The word size of the current platform, which may be 64 or 32 bits.
-- skip: platform

--| instance instLTFin {n : Nat} : LT (Fin n)

--| instance instLEFin {n : Nat} : LE (Fin n)

--| def Fin.Internal.ofNat (n : Nat) (hn : 0 < n) (a : Nat) : Fin n
--|   Returns `a` modulo `n` as a `Fin n`.
--|
--|   This function exists for bootstrapping purposes. Use `Fin.ofNat` instead.
-- total

--| def BitVec.decEq {w : Nat} (x y : BitVec w) : Decidable (x = y)
--|   Bitvectors have decidable equality.
--|
--|   This should be used via the instance `DecidableEq (BitVec w)`.
-- skip: machine numbers (wrap-around is their specification)

--| def BitVec.ofNatLT {w : Nat} (i : Nat) (p : i < 2 ^ w) : BitVec w
--|   The `BitVec` with value `i`, given a proof that `i < 2^w`.
-- skip: machine numbers (wrap-around is their specification)

--| def BitVec.ofNat (n i : Nat) : BitVec n
--|   The bitvector with value `i mod 2^n`.
--|
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `0#n` in identifiers is `zero` (not `ofNat_zero`).
--|
--|   * The recommended spelling of `1#n` in identifiers is `one` (not `ofNat_one`).
-- skip: machine numbers (wrap-around is their specification)

--| def BitVec.toNat {w : Nat} (x : BitVec w) : Nat
--|   Return the underlying `Nat` that represents a bitvector.
--|
--|   This is O(1) because `BitVec` is a (zero-cost) wrapper around a `Nat`.
-- skip: machine numbers (wrap-around is their specification)

--| instance instLTBitVec {w : Nat} : LT (BitVec w)

--| instance instLEBitVec {w : Nat} : LE (BitVec w)

--| abbrev UInt8.size : Nat
--|   The number of distinct values representable by `UInt8`, that is, `2^8 = 256`.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt8.ofNatLT (n : Nat) (h : n < UInt8.size) : UInt8
--|   Converts a natural number to an 8-bit unsigned integer. Requires a proof that the number is
--|   small enough to be representable without overflow; it must be smaller than `2^8`.
--|
--|   This function is overridden at runtime with an efficient implementation.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt8.ofNat (n : Nat) : UInt8
--|   Converts a natural number to an 8-bit unsigned integer, wrapping on overflow.
--|
--|   This function is overridden at runtime with an efficient implementation.
--|
--|   Examples:
--|   * `UInt8.ofNat 5 = 5`
--|   * `UInt8.ofNat 255 = 255`
--|   …
-- skip: machine numbers (wrap-around is their specification)

--| def UInt8.decEq (a b : UInt8) : Decidable (a = b)
--|   Decides whether two 8-bit unsigned integers are equal. Usually accessed via the `DecidableEq
--|   UInt8` instance.
--|
--|   This function is overridden at runtime with an efficient implementation.
--|
--|   Examples:
--|   * `UInt8.decEq 123 123 = .isTrue rfl`
--|   …
-- skip: machine numbers (wrap-around is their specification)

--| def UInt8.lt (a b : UInt8) : Prop
--|   Strict inequality of 8-bit unsigned integers, defined as inequality of the corresponding
--|   natural numbers. Usually accessed via the `<` operator.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt8.le (a b : UInt8) : Prop
--|   Non-strict inequality of 8-bit unsigned integers, defined as inequality of the corresponding
--|   natural numbers. Usually accessed via the `≤` operator.
-- skip: machine numbers (wrap-around is their specification)

--| instance instLTUInt8 : LT UInt8

--| instance instLEUInt8 : LE UInt8

--| abbrev UInt16.size : Nat
--|   The number of distinct values representable by `UInt16`, that is, `2^16 = 65536`.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt16.ofNatLT (n : Nat) (h : n < UInt16.size) : UInt16
--|   Converts a natural number to a 16-bit unsigned integer. Requires a proof that the number is
--|   small enough to be representable without overflow; it must be smaller than `2^16`.
--|
--|   This function is overridden at runtime with an efficient implementation.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt16.decEq (a b : UInt16) : Decidable (a = b)
--|   Decides whether two 16-bit unsigned integers are equal. Usually accessed via the `DecidableEq
--|   UInt16` instance.
--|
--|   This function is overridden at runtime with an efficient implementation.
--|
--|   Examples:
--|   * `UInt16.decEq 123 123 = .isTrue rfl`
--|   …
-- skip: machine numbers (wrap-around is their specification)

--| abbrev UInt32.size : Nat
--|   The number of distinct values representable by `UInt32`, that is, `2^32 = 4294967296`.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt32.ofNatLT (n : Nat) (h : n < UInt32.size) : UInt32
--|   Converts a natural number to a 32-bit unsigned integer. Requires a proof that the number is
--|   small enough to be representable without overflow; it must be smaller than `2^32`.
--|
--|   This function is overridden at runtime with an efficient implementation.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt32.toNat (n : UInt32) : Nat
--|   Converts a 32-bit unsigned integer to an arbitrary-precision natural number.
--|
--|   This function is overridden at runtime with an efficient implementation.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt32.decEq (a b : UInt32) : Decidable (a = b)
--|   Decides whether two 32-bit unsigned integers are equal. Usually accessed via the `DecidableEq
--|   UInt32` instance.
--|
--|   This function is overridden at runtime with an efficient implementation.
--|
--|   Examples:
--|   * `UInt32.decEq 123 123 = .isTrue rfl`
--|   …
-- skip: machine numbers (wrap-around is their specification)

--| instance instLTUInt32 : LT UInt32

--| instance instLEUInt32 : LE UInt32

--| instance instMaxUInt32 : Max UInt32

--| instance instMinUInt32 : Min UInt32

--| abbrev UInt64.size : Nat
--|   The number of distinct values representable by `UInt64`, that is, `2^64 =
--|   18446744073709551616`.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt64.ofNatLT (n : Nat) (h : n < UInt64.size) : UInt64
--|   Converts a natural number to a 64-bit unsigned integer. Requires a proof that the number is
--|   small enough to be representable without overflow; it must be smaller than `2^64`.
--|
--|   This function is overridden at runtime with an efficient implementation.
-- skip: machine numbers (wrap-around is their specification)

--| def UInt64.decEq (a b : UInt64) : Decidable (a = b)
--|   Decides whether two 64-bit unsigned integers are equal. Usually accessed via the `DecidableEq
--|   UInt64` instance.
--|
--|   This function is overridden at runtime with an efficient implementation.
--|
--|   Examples:
--|   * `UInt64.decEq 123 123 = .isTrue rfl`
--|   …
-- skip: machine numbers (wrap-around is their specification)

--| abbrev USize.size : Nat
--|   The number of distinct values representable by `USize`, that is, `2^System.Platform.numBits`.
-- skip: machine numbers (wrap-around is their specification)

--| def USize.ofNatLT (n : Nat) (h : n < USize.size) : USize
--|   Converts a natural number to a `USize`. Requires a proof that the number is small enough to be
--|   representable without overflow.
--|
--|   This function is overridden at runtime with an efficient implementation.
-- skip: machine numbers (wrap-around is their specification)

--| def USize.decEq (a b : USize) : Decidable (a = b)
--|   Decides whether two word-sized unsigned integers are equal. Usually accessed via the
--|   `DecidableEq USize` instance.
--|
--|   This function is overridden at runtime with an efficient implementation.
--|
--|   Examples:
--|   * `USize.decEq 123 123 = .isTrue rfl`
--|   …
-- skip: machine numbers (wrap-around is their specification)

--| abbrev Nat.isValidChar (n : Nat) : Prop
--|   A `Nat` denotes a valid Unicode code point if it is less than `0x110000` and it is also not a
--|   surrogate code point (the range `0xd800` to `0xdfff` inclusive).
-- total

--| abbrev UInt32.isValidChar (n : UInt32) : Prop
--|   A `UInt32` denotes a valid Unicode code point if it is less than `0x110000` and it is also not
--|   a surrogate code point (the range `0xd800` to `0xdfff` inclusive).
-- skip: machine numbers (wrap-around is their specification)

--| def Char.ofNatAux (n : Nat) (h : n.isValidChar) : Char
--|   Pack a `Nat` encoding a valid codepoint into a `Char`. This function is overridden with a
--|   native implementation.
-- total

--| def Char.ofNat (n : Nat) : Char
--|   Converts a `Nat` into a `Char`. If the `Nat` does not encode a valid Unicode scalar value,
--|   `'\0'` is returned instead.
-- `'\0'` for a `Nat` that is not a Unicode scalar value.
declare_well_defined (n : Nat) : Char.ofNat n if n.isValidChar

--| def Char.utf8Size (c : Char) : Nat
--|   Returns the number of bytes required to encode this `Char` in UTF-8.
-- skip: string and byte-array internals

--| def Option.getD.{u_1} {α : Type u_1} (opt : Option α) (dflt : α) : α
--|   Gets an optional value, returning a given default on `none`.
--|
--|   This function is `@[macro_inline]`, so `dflt` will not be evaluated unless `opt` turns out to
--|   be `none`.
--|
--|   Examples:
--|   * `(some "hello").getD "goodbye" = "hello"`
--|   * `none.getD "goodbye" = "goodbye"`
-- total

--| def Option.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) : Option α → Option β
--|   Apply a function to an optional value, if present.
--|
--|   From the perspective of `Option` as a container with at most one value, this is analogous to
--|   `List.map`. It can also be accessed via the `Functor Option` instance.
--|
--|   Examples:
--|   * `(none : Option Nat).map (· + 1) = none`
--|   * `(some 3).map (· + 1) = some 4`
-- total

--| def List.beq.{u} {α : Type u} [BEq α] (a b : List α) : Bool
--|   Checks whether two lists have the same length and their elements are pairwise `BEq`. Normally
--|   used via the `==` operator.
-- total

--| def List.hasDecEq.{u} {α : Type u} [d : DecidableEq α] (a b : List α) : Decidable (a = b)
--|   Implements decidable equality for `List α`, assuming `α` has decidable equality.
-- total

--| def List.length.{u_1} {α : Type u_1} : List α → Nat
--|   The length of a list.
--|
--|   This function is overridden in the compiler to `lengthTR`, which uses constant stack space.
--|
--|   Examples:
--|   * `([] : List String).length = 0`
--|   * `["green", "brown"].length = 2`
-- total

--| def List.lengthTRAux.{u_1} {α : Type u_1} : List α → Nat → Nat
--|   Auxiliary function for `List.lengthTR`.
-- total

--| def List.lengthTR.{u_1} {α : Type u_1} (as : List α) : Nat
--|   The length of a list.
--|
--|   This is a tail-recursive version of `List.length`, used to implement `List.length` without
--|   running out of stack space.
--|
--|   Examples:
--|   * `([] : List String).lengthTR = 0`
--|   * `["green", "brown"].lengthTR = 2`
-- total

--| def List.get.{u} {α : Type u} (as : List α) : Fin as.length → α
--|   Returns the element at the provided index, counting from `0`.
--|
--|   In other words, for `i : Fin as.length`, `as.get i` returns the `i`'th element of the list
--|   `as`. Because the index is a `Fin` bounded by the list's length, the index will never be out
--|   of bounds.
--|
--|   Examples:
--|   …
-- total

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

--| def List.foldl.{u, v} {α : Type u} {β : Type v} (f : α → β → α) (init : α) : List β → α
--|   Folds a function over a list from the left, accumulating a value starting with `init`. The
--|   accumulated value is combined with the each element of the list in order, using `f`.
--|
--|   Examples:
--|   * `[a, b, c].foldl f z  = f (f (f z a) b) c`
--|   * `[1, 2, 3].foldl (· ++ toString ·) "" = "123"`
--|   * `[1, 2, 3].foldl (s!"({·} {·})") "" = "((( 1) 2) 3)"`
-- total

--| def List.concat.{u} {α : Type u} : List α → α → List α
--|   Adds an element to the *end* of a list.
--|
--|   The added element is the last element of the resulting list.
--|
--|   Examples:
--|   * `List.concat ["red", "yellow"] "green" = ["red", "yellow", "green"]`
--|   * `List.concat [1, 2, 3] 4 = [1, 2, 3, 4]`
--|   * `List.concat [] () = [()]`
-- total

--| def List.append.{u_1} {α : Type u_1} (xs ys : List α) : List α
--|   Appends two lists. Normally used via the `++` operator.
--|
--|   Appending lists takes time proportional to the length of the first list: `O(|xs|)`.
--|
--|   Examples:
--|   * `[1, 2, 3] ++ [4, 5] = [1, 2, 3, 4, 5]`.
--|   * `[] ++ [4, 5] = [4, 5]`.
--|   * `[1, 2, 3] ++ [] = [1, 2, 3]`.
-- total

--| def List.flatten.{u_1} {α : Type u_1} : List (List α) → List α
--|   Concatenates a list of lists into a single list, preserving the order of the elements.
--|
--|   `O(|flatten L|)`.
--|
--|   Examples:
--|   * `[["a"], ["b", "c"]].flatten = ["a", "b", "c"]`
--|   * `[["a"], [], ["b", "c"], ["d", "e", "f"]].flatten = ["a", "b", "c", "d", "e", "f"]`
-- total

--| def List.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (l : List α) : List β
--|   Applies a function to each element of the list, returning the resulting list of values.
--|
--|   `O(|l|)`.
--|
--|   Examples:
--|   * `[a, b, c].map f = [f a, f b, f c]`
--|   * `[].map Nat.succ = []`
--|   …
-- total

--| def List.flatMap.{u, v} {α : Type u} {β : Type v} (b : α → List β) (as : List α) : List β
--|   Applies a function that returns a list to each element of a list, and concatenates the
--|   resulting lists.
--|
--|   Examples:
--|   * `[2, 3, 2].flatMap List.range = [0, 1, 0, 1, 2, 0, 1]`
--|   * `["red", "blue"].flatMap String.toList = ['r', 'e', 'd', 'b', 'l', 'u', 'e']`
-- total

--| abbrev List.toArray.{u_1} {α : Type u_1} (xs : List α) : Array α
--|   Converts a `List α` into an `Array α`.
--|
--|   `O(|xs|)`. At runtime, this operation is implemented by `List.toArrayImpl` and takes time
--|   linear in the length of the list. `List.toArray` should be used instead of `Array.mk`.
--|
--|   Examples:
--|   * `[1, 2, 3].toArray = #[1, 2, 3]`
--|   * `["monday", "wednesday", friday"].toArray = #["monday", "wednesday", friday"].`
-- total

--| def Array.mkEmpty.{u} {α : Type u} (c : Nat) : Array α
--|   Constructs a new empty array with initial capacity `c`.
--|
--|   This will be deprecated in favor of `Array.emptyWithCapacity` in the future.
-- total

--| def Array.emptyWithCapacity.{u} {α : Type u} (c : Nat) : Array α
--|   Constructs a new empty array with initial capacity `c`.
-- total

--| def Array.empty.{u} {α : Type u} : Array α
--|   Constructs a new empty array with initial capacity `0`.
--|
--|   Use `Array.emptyWithCapacity` to create an array with a greater initial capacity.
-- total

--| def Array.size.{u} {α : Type u} (a : Array α) : Nat
--|   Gets the number of elements stored in an array.
--|
--|   This is a cached value, so it is `O(1)` to access. The space allocated for an array, referred
--|   to as its _capacity_, is at least as large as its size, but may be larger. The capacity of an
--|   array is an internal detail that's not observable by Lean code.
-- total

--| opaque Array.getInternalBorrowed.{u} {α : Type u} (a : Array α) (i : Nat) (h : i < a.size) :
--|    α
--|   Version of `Array.getInternal` that does not increment the reference count of its result.
--|
--|   This is only intended for direct use by the compiler.
-- total

--| def Array.getInternal.{u} {α : Type u} (a : Array α) (i : Nat) (h : i < a.size) : α
--|   Use the indexing notation `a[i]` instead.
--|
--|   Access an element from an array without needing a runtime bounds checks, using a `Nat` index
--|   and a proof that it is in bounds.
--|
--|   This function does not use `get_elem_tactic` to automatically find the proof that the index is
--|   in bounds. This is because the tactic itself needs to look up values in arrays.
-- total

--| abbrev Array.getD.{u_1} {α : Type u_1} (a : Array α) (i : Nat) (v₀ : α) : α
--|   Returns the element at the provided index, counting from `0`. Returns the fallback value `v₀`
--|   if the index is out of bounds.
--|
--|   To return an `Option` depending on whether the index is in bounds, use `a[i]?`. To panic if
--|   the index is out of bounds, use `a[i]!`.
--|
--|   Examples:
--|   …
-- total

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

--| def Array.push.{u} {α : Type u} (a : Array α) (v : α) : Array α
--|   Adds an element to the end of an array. The resulting array's size is one greater than the
--|   input array. If there are no other references to the array, then it is modified in-place.
--|
--|   This takes amortized `O(1)` time because `Array α` is represented by a dynamic array.
--|
--|   Examples:
--|   * `#[].push "apple" = #["apple"]`
--|   * `#["apple"].push "orange" = #["apple", "orange"]`
-- total

--| def Array.mkArray0.{u} {α : Type u} : Array α
--|   Create array `#[]`
-- total

--| def Array.mkArray1.{u} {α : Type u} (a₁ : α) : Array α
--|   Create array `#[a₁]`
-- total

--| def Array.mkArray2.{u} {α : Type u} (a₁ a₂ : α) : Array α
--|   Create array `#[a₁, a₂]`
-- total

--| def Array.mkArray3.{u} {α : Type u} (a₁ a₂ a₃ : α) : Array α
--|   Create array `#[a₁, a₂, a₃]`
-- total

--| def Array.mkArray4.{u} {α : Type u} (a₁ a₂ a₃ a₄ : α) : Array α
--|   Create array `#[a₁, a₂, a₃, a₄]`
-- total

--| def Array.mkArray5.{u} {α : Type u} (a₁ a₂ a₃ a₄ a₅ : α) : Array α
--|   Create array `#[a₁, a₂, a₃, a₄, a₅]`
-- total

--| def Array.mkArray6.{u} {α : Type u} (a₁ a₂ a₃ a₄ a₅ a₆ : α) : Array α
--|   Create array `#[a₁, a₂, a₃, a₄, a₅, a₆]`
-- total

--| def Array.mkArray7.{u} {α : Type u} (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) : Array α
--|   Create array `#[a₁, a₂, a₃, a₄, a₅, a₆, a₇]`
-- total

--| def Array.mkArray8.{u} {α : Type u} (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : α) : Array α
--|   Create array `#[a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈]`
-- total

--| def Array.appendCore.{u} {α : Type u} (as bs : Array α) : Array α
--|   Slower `Array.append` used in quotations.
-- total

--| def Array.appendCore.loop.{u} {α : Type u} (bs : Array α) (i j : Nat) (as : Array α) :
--|    Array α
-- skip: implementation detail of `Array.appendCore`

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

--| def Array.extract.loop.{u_1} {α : Type u_1} (as : Array α) (i j : Nat) (bs : Array α) :
--|    Array α
-- skip: implementation detail of `Array.extract`

--| def ByteArray.emptyWithCapacity (c : Nat) : ByteArray
--|   Constructs a new empty byte array with initial capacity `c`.
-- skip: string and byte-array internals

--| def ByteArray.empty : ByteArray
--|   Constructs a new empty byte array with initial capacity `0`.
--|
--|   Use `ByteArray.emptyWithCapacity` to create an array with a greater initial capacity.
-- skip: string and byte-array internals

--| def ByteArray.push : ByteArray → UInt8 → ByteArray
--|   Adds an element to the end of an array. The resulting array's size is one greater than the
--|   input array. If there are no other references to the array, then it is modified in-place.
--|
--|   This takes amortized `O(1)` time because `ByteArray` is represented by a dynamic array.
-- skip: string and byte-array internals

--| def List.toByteArray (bs : List UInt8) : ByteArray
--|   Converts a list of bytes into a `ByteArray`.
-- skip: string and byte-array internals

--| def List.toByteArray.loop : List UInt8 → ByteArray → ByteArray
-- skip: string and byte-array internals

--| def ByteArray.size : ByteArray → Nat
--|   Returns the number of bytes in the byte array.
--|
--|   This is the number of bytes actually in the array, as distinct from its capacity, which is the
--|   amount of memory presently allocated for the array.
-- skip: string and byte-array internals

--| def String.utf8EncodeChar (c : Char) : List UInt8
--|   Returns the sequence of bytes in a character's UTF-8 encoding.
-- skip: string and byte-array internals

--| def List.utf8Encode (l : List Char) : ByteArray
--|   Encode a list of characters (Unicode scalar value) in UTF-8. This is an inefficient model
--|   implementation. Use `List.asString` instead.
-- skip: string and byte-array internals

--| def String.ofList (data : List Char) : String
--|   Creates a string that contains the characters in a list, in order.
--|
--|   Examples:
--|   * `String.ofList ['L', '∃', '∀', 'N'] = "L∃∀N"`
--|   * `String.ofList [] = ""`
--|   * `String.ofList ['a', 'a', 'a'] = "aaa"`
-- total

--| def String.decEq (s₁ s₂ : String) : Decidable (s₁ = s₂)
--|   Decides whether two strings are equal. Normally used via the `DecidableEq String` instance and
--|   the `=` operator.
--|
--|   At runtime, this function is overridden with an efficient native implementation.
-- total

--| def Substring.Raw.bsize : Substring.Raw → Nat
--|   The number of bytes used by the string's UTF-8 encoding.
-- skip: string and byte-array internals

--| def String.utf8ByteSize (s : String) : Nat
--|   The number of bytes used by the string's UTF-8 encoding.
--|
--|   At runtime, this function takes constant time because the byte length of strings is cached.
-- skip: string and byte-array internals

--| def String.rawEndPos (s : String) : String.Pos.Raw
--|   A UTF-8 byte position that points at the end of a string, just after the last character.
--|
--|   * `"abc".rawEndPos = ⟨3⟩`
--|   * `"L∃∀N".rawEndPos = ⟨8⟩`
-- skip: string and byte-array internals

--| def String.toRawSubstring (s : String) : Substring.Raw
--|   Converts a `String` into a `Substring` that denotes the entire string.
-- skip: string and byte-array internals

--| def String.toRawSubstring' (s : String) : Substring.Raw
--|   Converts a `String` into a `Substring` that denotes the entire string.
--|
--|   This is a version of `String.toRawSubstring` that doesn't have an `@[inline]` annotation.
-- skip: string and byte-array internals

--| def unsafeCast.{u, v} {α : Sort u} {β : Sort v} (a : α) : β
--|   This function will cast a value of type `α` to type `β`, and is a no-op in the compiler. This
--|   function is **extremely dangerous** because there is no guarantee that types `α` and `β` have
--|   the same data representation, and this can lead to memory unsafety. It is also logically
--|   unsound, since you could just cast `True` to `False`. For all those reasons this function is
--|   marked as `unsafe`.
--|
--|   It is implemented by lifting both `α` and `β` into a common universe, and then using `cast
--|   …
-- skip: unsafe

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

--| abbrev liftM.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {n : Type u_1 → Type u_3}
--|    [self : MonadLiftT m n] {α : Type u_1} : m α → n α
--|   Translates an action from monad `m` into monad `n`.
-- skip: monads and control flow

--| instance instMonadLiftTOfMonadLift.{u_1, u_2, u_3, u_4} (m : Type u_1 → Type u_2)
--|    (n : Type u_1 → Type u_3) (o : Type u_1 → Type u_4) [MonadLift n o]
--|    [MonadLiftT m n] : MonadLiftT m o

--| instance instMonadLiftT.{u_1, u_2} (m : Type u_1 → Type u_2) : MonadLiftT m m

--| instance instMonadEvalOfMonadLift.{u_1, u_2, u_3} {m : Type u_1 → Type u_2}
--|    {n : Type u_1 → Type u_3} [MonadLift m n] : MonadEval m n

--| instance instMonadEvalTOfMonadEval.{u_1, u_2, u_3, u_4} (m : Type u_1 → Type u_2)
--|    (n : Type u_1 → Type u_3) (o : Type u_1 → Type u_4) [MonadEval n o]
--|    [MonadEvalT m n] : MonadEvalT m o

--| instance instMonadEvalT.{u_1, u_2} (m : Type u_1 → Type u_2) : MonadEvalT m m

--| instance instMonadFunctorTOfMonadFunctor.{u_1, u_2, u_3, u_4} (m : Type u_1 → Type u_2)
--|    (n : Type u_1 → Type u_3) (o : Type u_1 → Type u_4) [MonadFunctor n o]
--|    [MonadFunctorT m n] : MonadFunctorT m o

--| instance monadFunctorRefl.{u_1, u_2} (m : Type u_1 → Type u_2) : MonadFunctorT m m

--| abbrev throwThe.{u, v, w} (ε : Type u) {m : Type v → Type w} [MonadExceptOf ε m] {α : Type v}
--|    (e : ε) : m α
--|   Throws an exception, with the exception type specified explicitly. This is useful when a monad
--|   supports throwing more than one type of exception.
--|
--|   Use `throw` for a version that expects the exception type to be inferred from `m`.
-- skip: monads and control flow

--| abbrev tryCatchThe.{u, v, w} (ε : Type u) {m : Type v → Type w} [MonadExceptOf ε m]
--|    {α : Type v} (x : m α) (handle : ε → m α) : m α
--|   Catches errors, recovering using `handle`. The exception type is specified explicitly. This is
--|   useful when a monad supports throwing or handling more than one type of exception.
--|
--|   Use `tryCatch`, for a version that expects the exception type to be inferred from `m`.
-- skip: monads and control flow

--| def MonadExcept.ofExcept.{u_1, u_2, u_3} {m : Type u_1 → Type u_2} {ε : Type u_3}
--|    {α : Type u_1} [Monad m] [MonadExcept ε m] : Except ε α → m α
--|   Re-interprets an `Except ε` action in an exception monad `m`, succeeding if it succeeds and
--|   throwing an exception if it throws an exception.
-- skip: monads and control flow

--| instance instMonadExceptOfMonadExceptOf.{u, v, w} (ε : Type u) (m : Type v → Type w)
--|    [MonadExceptOf ε m] : MonadExcept ε m

--| def MonadExcept.orElse.{u, v, w} {ε : Type u} {m : Type v → Type w} [MonadExcept ε m]
--|    {α : Type v} (t₁ : m α) (t₂ : Unit → m α) : m α
--|   Unconditional error recovery that ignores which exception was thrown. Usually used via the
--|   `<|>` operator.
--|
--|   If both computations throw exceptions, then the result is the second exception.
-- skip: monads and control flow

--| instance MonadExcept.instOrElse.{u, v, w} {ε : Type u} {m : Type v → Type w} [MonadExcept ε m]
--|    {α : Type v} : OrElse (m α)

--| def ReaderT.{u, v} (ρ : Type u) (m : Type u → Type v) (α : Type u) : Type (max u v)
--|   Adds the ability to access a read-only value of type `ρ` to a monad. The value can be locally
--|   overridden by `withReader`, but it cannot be mutated.
--|
--|   Actions in the resulting monad are functions that take the local value as a parameter,
--|   returning ordinary actions in `m`.
-- skip: monads and control flow

--| def ReaderT.mk.{u, v} {ρ : Type u} {m : Type u → Type v} {α : Type u} (x : ρ → m α) :
--|    ReaderT ρ m α
--|   Interpret `ρ → m α` as an element of `ReaderT ρ m α`.
-- skip: monads and control flow

--| def ReaderT.run.{u, v} {ρ : Type u} {m : Type u → Type v} {α : Type u} (x : ReaderT ρ m α)
--|    (r : ρ) : m α
--|   Executes an action from a monad with a read-only value in the underlying monad `m`.
-- skip: monads and control flow

--| instance ReaderT.instMonadLift.{u, v} {ρ : Type u} {m : Type u → Type v} :
--|    MonadLift m (ReaderT ρ m)

--| instance ReaderT.instMonadExceptOf.{u, v, u_1} {ρ : Type u} {m : Type u → Type v}
--|    (ε : Type u_1) [MonadExceptOf ε m] : MonadExceptOf ε (ReaderT ρ m)

--| def ReaderT.read.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] : ReaderT ρ m ρ
--|   Retrieves the reader monad's local value. Typically accessed via `read`, or via `readThe` when
--|   more than one local value is available.
-- skip: monads and control flow

--| def ReaderT.pure.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] {α : Type u}
--|    (a : α) : ReaderT ρ m α
--|   Returns the provided value `a`, ignoring the reader monad's local value. Typically used via
--|   `Pure.pure`.
-- skip: monads and control flow

--| def ReaderT.bind.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] {α β : Type u}
--|    (x : ReaderT ρ m α) (f : α → ReaderT ρ m β) : ReaderT ρ m β
--|   Sequences two reader monad computations. Both are provided with the local value, and the
--|   second is passed the value of the first. Typically used via the `>>=` operator.
-- skip: monads and control flow

--| instance ReaderT.instFunctorOfMonad.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] :
--|    Functor (ReaderT ρ m)

--| instance ReaderT.instApplicativeOfMonad.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] :
--|    Applicative (ReaderT ρ m)

--| instance ReaderT.instMonad.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] :
--|    Monad (ReaderT ρ m)

--| instance ReaderT.instMonadFunctor.{u_1, u_2} (ρ : Type u_1) (m : Type u_1 → Type u_2) :
--|    MonadFunctor m (ReaderT ρ m)

--| def ReaderT.adapt.{u, v} {ρ : Type u} {m : Type u → Type v} {ρ' α : Type u} (f : ρ' → ρ) :
--|    ReaderT ρ m α → ReaderT ρ' m α
--|   Modifies a reader monad's local value with `f`. The resulting computation applies `f` to the
--|   incoming local value and passes the result to the inner computation.
-- skip: monads and control flow

--| def readThe.{u, v} (ρ : Type u) {m : Type u → Type v} [MonadReaderOf ρ m] : m ρ
--|   Retrieves the local value whose type is `ρ`.  This is useful when a monad supports reading
--|   more than one type of value.
--|
--|   Use `read` for a version that expects the type `ρ` to be inferred from `m`.
-- skip: monads and control flow

--| instance instMonadReaderOfMonadReaderOf.{u, v} (ρ : Type u) (m : Type u → Type v)
--|    [MonadReaderOf ρ m] : MonadReader ρ m

--| instance instMonadReaderOfOfMonadLift.{u, v, w} {ρ : Type u} {m : Type u → Type v}
--|    {n : Type u → Type w} [MonadLift m n] [MonadReaderOf ρ m] : MonadReaderOf ρ n

--| instance instMonadReaderOfReaderTOfMonad.{u, v} {ρ : Type u} {m : Type u → Type v} [Monad m] :
--|    MonadReaderOf ρ (ReaderT ρ m)

--| def withTheReader.{u, v} (ρ : Type u) {m : Type u → Type v} [MonadWithReaderOf ρ m]
--|    {α : Type u} (f : ρ → ρ) (x : m α) : m α
--|   Locally modifies the reader monad's value while running an action, with the reader monad's
--|   local value type specified explicitly. This is useful when a monad supports reading more than
--|   one type of value.
--|
--|   During the inner action `x`, reading the value returns `f` applied to the original value.
--|   After control returns from `x`, the reader monad's value is restored.
--|
--|   Use `withReader` for a version that expects the local value's type to be inferred from `m`.
-- skip: monads and control flow

--| instance instMonadWithReaderOfMonadWithReaderOf.{u, v} (ρ : Type u) (m : Type u → Type v)
--|    [MonadWithReaderOf ρ m] : MonadWithReader ρ m

--| instance instMonadWithReaderOfOfMonadFunctor.{u, v} {ρ : Type u} {m n : Type u → Type v}
--|    [MonadFunctor m n] [MonadWithReaderOf ρ m] : MonadWithReaderOf ρ n

--| instance instMonadWithReaderOfReaderT.{u, v} {ρ : Type u} {m : Type u → Type v} :
--|    MonadWithReaderOf ρ (ReaderT ρ m)

--| abbrev getThe.{u, v} (σ : Type u) {m : Type u → Type v} [MonadStateOf σ m] : m σ
--|   Gets the current state that has the explicitly-provided type `σ`. When the current monad has
--|   multiple state types available, this function selects one of them.
-- skip: monads and control flow

--| abbrev modifyThe.{u, v} (σ : Type u) {m : Type u → Type v} [MonadStateOf σ m] (f : σ → σ) :
--|    m PUnit
--|   Mutates the current state that has the explicitly-provided type `σ`, replacing its value with
--|   the result of applying `f` to it. When the current monad has multiple state types available,
--|   this function selects one of them.
--|
--|   It is equivalent to `do set (f (← get))`. However, using `modify` may lead to higher
--|   performance because it doesn't add a new reference to the state value. Additional references
--|   can inhibit in-place updates of data.
-- skip: monads and control flow

--| abbrev modifyGetThe.{u, v} {α : Type u} (σ : Type u) {m : Type u → Type v} [MonadStateOf σ m]
--|    (f : σ → α × σ) : m α
--|   Applies a function to the current state that has the explicitly-provided type `σ`. The
--|   function both computes a new state and a value. The new state replaces the current state, and
--|   the value is returned.
--|
--|   It is equivalent to `do let (a, s) := f (← getThe σ); set s; pure a`. However, using
--|   `modifyGetThe` may lead to higher performance because it doesn't add a new reference to the
--|   state value. Additional references can inhibit in-place updates of data.
-- skip: monads and control flow

--| instance instMonadStateOfMonadStateOf.{u, v} (σ : Type u) (m : Type u → Type v)
--|    [MonadStateOf σ m] : MonadState σ m

--| def modify.{u, v} {σ : Type u} {m : Type u → Type v} [MonadState σ m] (f : σ → σ) :
--|    m PUnit
--|   Mutates the current state, replacing its value with the result of applying `f` to it.
--|
--|   Use `modifyThe` to explicitly select a state type to modify.
--|
--|   It is equivalent to `do set (f (← get))`. However, using `modify` may lead to higher
--|   performance because it doesn't add a new reference to the state value. Additional references
--|   can inhibit in-place updates of data.
-- skip: monads and control flow

--| def getModify.{u, v} {σ : Type u} {m : Type u → Type v} [MonadState σ m] (f : σ → σ) : m σ
--|   Replaces the state with the result of applying `f` to it. Returns the old value of the state.
--|
--|   It is equivalent to `get <* modify f` but may be more efficient.
-- skip: monads and control flow

--| instance instMonadStateOfOfMonadLift.{u, v, w} {σ : Type u} {m : Type u → Type v}
--|    {n : Type u → Type w} [MonadLift m n] [MonadStateOf σ m] : MonadStateOf σ n

--| def EStateM.{u} (ε σ α : Type u) : Type u
--|   A combined state and exception monad in which exceptions do not automatically roll back the
--|   state.
--|
--|   Instances of `EStateM.Backtrackable` provide a way to roll back some part of the state if
--|   needed.
--|
--|   `EStateM ε σ` is equivalent to `ExceptT ε (StateM σ)`, but it is more efficient.
-- skip: monads and control flow

--| def EStateM.pure.{u} {ε σ α : Type u} (a : α) : EStateM ε σ α
--|   Returns a value without modifying the state or throwing an exception.
-- skip: monads and control flow

--| def EStateM.set.{u} {ε σ : Type u} (s : σ) : EStateM ε σ PUnit
--|   Replaces the current value of the mutable state with a new one.
-- skip: monads and control flow

--| def EStateM.get.{u} {ε σ : Type u} : EStateM ε σ σ
--|   Retrieves the current value of the monad's mutable state.
-- skip: monads and control flow

--| def EStateM.modifyGet.{u} {ε σ α : Type u} (f : σ → α × σ) : EStateM ε σ α
--|   Applies a function to the current state that both computes a new state and a value. The new
--|   state replaces the current state, and the value is returned.
--|
--|   It is equivalent to `do let (a, s) := f (← get); set s; pure a`. However, using `modifyGet`
--|   may lead to higher performance because it doesn't add a new reference to the state value.
--|   Additional references can inhibit in-place updates of data.
-- skip: monads and control flow

--| def EStateM.throw.{u} {ε σ α : Type u} (e : ε) : EStateM ε σ α
--|   Throws an exception of type `ε` to the nearest enclosing handler.
-- skip: monads and control flow

--| def EStateM.tryCatch.{u} {ε σ δ : Type u} [EStateM.Backtrackable δ σ] {α : Type u}
--|    (x : EStateM ε σ α) (handle : ε → EStateM ε σ α) : EStateM ε σ α
--|   Handles exceptions thrown in the combined error and state monad.
--|
--|   The `Backtrackable δ σ` instance is used to save a snapshot of part of the state prior to
--|   running `x`. If an exception is caught, the state is updated with the saved snapshot, rolling
--|   back part of the state. If no instance of `Backtrackable` is provided, a fallback instance in
--|   which `δ` is `Unit` is used, and no information is rolled back.
-- skip: monads and control flow

--| def EStateM.orElse.{u} {ε σ α δ : Type u} [EStateM.Backtrackable δ σ] (x₁ : EStateM ε σ α)
--|    (x₂ : Unit → EStateM ε σ α) : EStateM ε σ α
--|   Failure handling that does not depend on specific exception values.
--|
--|   The `Backtrackable δ σ` instance is used to save a snapshot of part of the state prior to
--|   running `x₁`. If an exception is caught, the state is updated with the saved snapshot, rolling
--|   back part of the state. If no instance of `Backtrackable` is provided, a fallback instance in
--|   which `δ` is `Unit` is used, and no information is rolled back.
-- skip: monads and control flow

--| def EStateM.adaptExcept.{u} {ε σ α ε' : Type u} (f : ε → ε') (x : EStateM ε σ α) :
--|    EStateM ε' σ α
--|   Transforms exceptions with a function, doing nothing on successful results.
-- skip: monads and control flow

--| def EStateM.bind.{u} {ε σ α β : Type u} (x : EStateM ε σ α) (f : α → EStateM ε σ β) :
--|    EStateM ε σ β
--|   Sequences two `EStateM ε σ` actions, passing the returned value from the first into the
--|   second.
-- skip: monads and control flow

--| def EStateM.map.{u} {ε σ α β : Type u} (f : α → β) (x : EStateM ε σ α) : EStateM ε σ β
--|   Transforms the value returned from an `EStateM ε σ` action using a function.
-- skip: monads and control flow

--| def EStateM.seqRight.{u} {ε σ α β : Type u} (x : EStateM ε σ α)
--|    (y : Unit → EStateM ε σ β) : EStateM ε σ β
--|   Sequences two `EStateM ε σ` actions, running `x` before `y`. The first action's return value
--|   is ignored.
-- skip: monads and control flow

--| instance EStateM.instMonad.{u} {ε σ : Type u} : Monad (EStateM ε σ)

--| instance EStateM.instOrElseOfBacktrackable.{u} {ε σ α δ : Type u} [EStateM.Backtrackable δ σ] :
--|    OrElse (EStateM ε σ α)

--| instance EStateM.instMonadStateOf.{u} {ε σ : Type u} : MonadStateOf σ (EStateM ε σ)

--| instance EStateM.instMonadExceptOfOfBacktrackable.{u} {ε σ δ : Type u}
--|    [EStateM.Backtrackable δ σ] : MonadExceptOf ε (EStateM ε σ)

--| def EStateM.run.{u} {ε σ α : Type u} (x : EStateM ε σ α) (s : σ) : EStateM.Result ε σ α
--|   Executes an `EStateM` action with the initial state `s`. The returned value includes the final
--|   state and indicates whether an exception was thrown or a value was returned.
-- skip: monads and control flow

--| def EStateM.run'.{u} {ε σ α : Type u} (x : EStateM ε σ α) (s : σ) : Option α
--|   Executes an `EStateM` with the initial state `s` for the returned value `α`, discarding the
--|   final state. Returns `none` if an unhandled exception was thrown.
-- skip: monads and control flow

--| def EStateM.dummySave.{u, u_1} {σ : Type u} : σ → PUnit
--|   The `save` implementation for `Backtrackable PUnit σ`.
-- skip: monads and control flow

--| def EStateM.dummyRestore.{u, u_1} {σ : Type u} : σ → PUnit → σ
--|   The `restore` implementation for `Backtrackable PUnit σ`.
-- skip: monads and control flow

--| instance EStateM.nonBacktrackable.{u} {σ : Type u} : EStateM.Backtrackable PUnit σ

--| opaque mixHash (u₁ u₂ : UInt64) : UInt64
--|   An opaque hash mixing operation, used to implement hashing for products.
-- skip: hashing

--| opaque String.hash (s : String) : UInt64
--|   Computes a hash for strings.
-- skip: hashing

/-! ## Tags of operations not declared in this module -/
