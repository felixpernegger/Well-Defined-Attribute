module

public import WellDefined

/-!
# Playground 2: how `@[well_defined]` treats edge cases

`Playground.lean` shows the API. This file shows the *semantics*: what exactly is checked, what is
assumed while checking, and where a passing check says less than one might think. The short text
that goes with it is `doc/well_defined.pdf`; its sections have the same numbers.

The file needs only the core library (no Mathlib), so it checks in seconds: open it and read the
infoview, or run `lake env lean PlaygroundEdgeCases.lean`. Every claim is a `#guard_msgs` test, so
the comments cannot drift from the behaviour: change an example and see what happens.

Three instruments are used throughout:
* `#check well_defined% e`: the obligations of the term `e`, as one proposition;
* `#check foo.well_defined`: the certificate of `foo`, i.e. the obligations that were proven;
* the error of a failing check, which lists the obligations that are left.

0. Setup: tags at the bottom are claims
1. One tag, two jobs
2. The obligations of a term: left to right, with a growing context
3. The type and the conditions of a declaration
4. Finding the conditions of a term
5. Functions: everywhere, unless delegated
6. Recursion and declarations without a body
7. Proving the obligations
8. What a passing check does not tell you
-/

@[expose] public section

set_option linter.unusedVariables false
set_option pp.unicode.fun true
-- Untagged definitions are used on purpose below; the linter is shown in part 8.
set_option linter.wellDefined.untagged false

open WellDefined

/-! ## 0. Setup: tags at the bottom are claims

`/` and `-` on `Nat` return junk (`a / 0 = 0`, `2 - 5 = 0`). A *pattern* records where they are
meaningful. -/

declare_well_defined (a b : Nat) : a / b if b ≠ 0
declare_well_defined (a b : Nat) : a - b if b ≤ a

-- A pattern is checked like a definition, against the value of its head: `a / b` unfolds through
-- the instances to `Nat.div a b`. But `Nat.div` has no tag, so there is nothing to prove, and the
-- certificate is `True`. A tag at the bottom of the hierarchy is a *claim* that a human reviews;
-- a check only makes a tag consistent with the tags below it (see also part 8).
/-- info: HDiv.hDiv.well_defined : True -/
#guard_msgs in
#check HDiv.hDiv.well_defined

/-! ## 1. One tag, two jobs

`@[well_defined if c]` on a definition (1) *registers* `c` as what every use has to establish and
(2) *checks* that the definition is well defined assuming `c`. -/

@[well_defined if b ≠ 0]
def safeDiv (a b : Nat) : Nat := a / b

-- (2) adds the certificate: the conjunction of the obligations, each in its own context.
/-- info: safeDiv.well_defined (a b : Nat) (h_wd : b ≠ 0) : b ≠ 0 -/
#guard_msgs in
#check safeDiv.well_defined

-- (1) does not depend on (2): if the check fails, the conditions are registered all the same.
/--
error: could not prove that 'uncovered' is well defined assuming its conditions, unsolved obligations:
a : Nat
h_wd : a < 100
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if a < 100]
def uncovered (a b : Nat) : Nat := a / b

-- So a use of `uncovered` needs `a < 100` and nothing else: the junk at `b = 0` is reported once,
-- at the definition, and not again at every use.
/--
info: uncovered a b is well defined if
  a < 100
-/
#guard_msgs in
#well_defined uncovered

-- The conditions only have to be sufficient, not necessary: this is a valid (and useless) tag.
@[well_defined if b = 7]
def strict (a b : Nat) : Nat := a / b

-- No conditions means "well defined on all inputs", and that is checked too. A constant is the
-- extreme case: a condition could not depend on anything.
@[well_defined]
def guardedDiv (a b : Nat) : Nat := if b = 0 then 0 else a / b

/--
error: could not prove that 'junkConst' is well defined assuming its conditions, unsolved obligations:
⊢ 0 ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def junkConst : Nat := 1 / 0

-- `if False` marks a definition as never meaningful; every use then has the obligation `False`.
@[well_defined if False]
def forbidden : Nat := 1 / 0

/-- info: False : Prop -/
#guard_msgs in
#check well_defined% (forbidden + 1)

-- A theorem has no conditions (its hypotheses play that role): `@[well_defined]` checks its
-- *statement*. The proof is never looked at, here it divides by zero.
@[well_defined]
theorem proofIsFree (a : Nat) : a = a := by
  have : a / 0 = 0 := Nat.div_zero a
  rfl

/--
error: a theorem has no well-definedness conditions; `@[well_defined]` checks that its statement is well defined
-/
#guard_msgs in
@[well_defined if a ≠ 0]
theorem noConditions (a : Nat) : a = a := rfl

-- A statement written as a definition `def … : Prop` is a definition: its value is checked.
@[well_defined]
def conjecture : Prop := ∀ n : Nat, 1 < n → n / (n - 1) ≤ n

-- Two obligations, `1 ≤ n` for `n - 1` and `n - 1 ≠ 0` for the division, both under `1 < n`.
/--
info: conjecture.well_defined : (∀ (n : Nat), 1 < n → 1 ≤ n) ∧ ∀ (n : Nat), 1 < n → n - 1 ≠ 0
-/
#guard_msgs in
#check conjecture.well_defined

-- The attribute is for a `def`, `abbrev`, `theorem`, `opaque`, `axiom` or constructor of the
-- current file. Everything else (other modules, notation, instances) gets a pattern.
/--
error: `well_defined` can only be applied to declarations of the current module; use `declare_well_defined (x : α) … : Nat.succ x … if [...]` instead
-/
#guard_msgs in
attribute [well_defined if n ≠ 0] Nat.succ

/-! ## 2. The obligations of a term: left to right, with a growing context

The checker walks a term from left to right. At an application it first visits the arguments,
then asks for the conditions of the application itself. Each obligation is recorded together with
everything that is known at that point: the binders passed, and the *guards* (the left side of an
`∧`, the condition of an `if`, the pattern of a `match` arm). -/

section

variable (n k : Nat) (l : List Nat)

-- Arguments first: `n - k` needs `k ≤ n`, then the division needs `n - k ≠ 0`.
/-- info: k ≤ n ∧ n - k ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (10 / (n - k))

-- A binder and a hypothesis are context for what follows.
/-- info: ∀ (m : Nat), m ≠ 0 → m ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (∀ m : Nat, m ≠ 0 → 10 / m = 5)

-- `∧`: the right side may assume the left side. The order matters.
/-- info: n ≠ 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n ≠ 0 ∧ 10 / n = 5)

/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (10 / n = 5 ∧ n ≠ 0)

-- `∨`: the right side may assume that the left side is false.
/-- info: ¬n = 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n = 0 ∨ 10 / n = 5)

-- `∃` is a binder like `∀`; `¬` and `decide` are ordinary functions, the `∧` inside still guards.
/-- info: ∀ (m : Nat), m ≠ 0 → m ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, m ≠ 0 ∧ 10 / m = 5)

/-- info: n ≠ 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (decide (¬(n ≠ 0 ∧ 10 / n = 5)))

-- `↔` does *not* guard: both sides have to be well defined on their own.
/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n ≠ 0 ↔ 10 / n = 5)

-- `if`: each branch knows the condition; the condition itself is checked without a guard.
/-- info: ¬n = 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (if n = 0 then 0 else 10 / n)

/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (if 10 / n = 5 then 0 else 1)

-- The same for `bif`, `&&` and `||`, with Boolean equations as guards.
/-- info: (n == 0) = false → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (bif n == 0 then 0 else 10 / n)

/-- info: (n != 0) = true → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n != 0 && 10 / n == 5)

/-- info: (n == 0) = false → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n == 0 || 10 / n == 5)

-- Nothing else is lazy. `max` evaluates both arguments, so no guard.
/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (max (10 / n) 1)

-- `match`: the discriminant is checked first, and each arm knows `discriminant = pattern`.
/-- info: ∀ (m : Nat), n = m.succ → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (match n with | 0 => 0 | m + 1 => 10 / n)

/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (match 10 / n with | 0 => 0 | m + 1 => m)

-- An arm also knows that the earlier, overlapping arms did not match: here `t = [] → False`,
-- because `[a]` came first.
/-- info: ∀ (head : Nat) (t : List Nat), l = head :: t → (t = [] → False) → t.length ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (match l with | [a] => a | _ :: t => 10 / t.length | [] => 0)

-- `let x := v; b` is checked as `b` with `v` substituted: `v` is checked where it is *used*, under
-- the guards around the use, and not at all if it is unused.
/-- info: k ≤ n → k ≤ n : Prop -/
#guard_msgs in
#check well_defined% (let r := n - k; if k ≤ n then r else 0)

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (let r := n - k; n)

-- An obligation keeps its whole context, also the parts that look unrelated (`k = 1` here): the
-- checker does not guess which hypotheses a proof will need.
/-- info: ∀ (m : Nat), k = 1 → m ≠ 0 → m ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (∀ m : Nat, k = 1 → m ≠ 0 → 10 / m = 5)

-- The same obligation in the same context is recorded once ...
/-- info: k ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n / k + (n + 1) / k)

-- ... but once per context: the second `n / k` sits behind the guard `n / k = 1`.
/-- info: k ≠ 0 ∧ (n / k = 1 → k ≠ 0) : Prop -/
#guard_msgs in
#check well_defined% (n / k = 1 ∧ n / k = 2)

-- Types are terms too: the type of a binder is checked before the binder is introduced. (The
-- second obligation is the same type again, as the implicit argument of `=`.)
/-- info: n ≠ 0 ∧ ∀ (m : Fin (10 / n + 1)), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (∀ m : Fin (10 / n + 1), m = m)

end

-- In a theorem, the hypotheses are binders, so each may only use the ones before it.
theorem lateHyp (a b : Nat) (h : a / b = 1) (hb : b ≠ 0) : True := trivial

/--
info: lateHyp a b h hb is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined_obligations lateHyp

/-! ## 3. The type and the conditions of a declaration

For a declaration the checker looks at, in this order: the types of the parameters and the result
type, the conditions of the tag, and the value. A condition is checked and from then on assumed as
soon as all parameters it mentions are there. -/

-- Without a condition, the junk in a type is found. (Twice: in the type of `i`, and in the value,
-- where the coercion `↑i` has this type as an implicit argument.)
/--
error: could not prove that 'inType' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0

n : Nat
i : Fin (10 / n + 1)
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def inType (n : Nat) (i : Fin (10 / n + 1)) : Nat := i

-- `n ≠ 0` only mentions `n`, so it is assumed right after `n`: for the type of `i`, the result
-- type and the value. This is sound because all of these are only reached through a use, and a use
-- has to establish the condition.
@[well_defined if n ≠ 0]
def inType' (n : Nat) (i : Fin (10 / n + 1)) : Fin (10 / n + 2) := ⟨i, by omega⟩

-- The certificate shows where `n ≠ 0` enters: before `i`.
/--
info: inType'.well_defined : (∀ (n : Nat), n ≠ 0 → n ≠ 0) ∧ ∀ (n : Nat), n ≠ 0 → ∀ (i : Fin (10 / n + 1)), n ≠ 0
-/
#guard_msgs in
#check inType'.well_defined

-- A condition waits for the *last* parameter it mentions, and the conditions keep their order. So
-- `n ≠ 0` listed after `c ≠ 0` is assumed only after `c`, too late for the type of `i`.
/--
error: could not prove that 'inTypeLate' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if [c ≠ 0, n ≠ 0]]
def inTypeLate (n : Nat) (i : Fin (10 / n + 1)) (c : Nat) : Nat := i / c

@[well_defined if [n ≠ 0, c ≠ 0]]
def inTypeOk (n : Nat) (i : Fin (10 / n + 1)) (c : Nat) : Nat := i / c

-- The conditions are terms, so they have to be well defined themselves, each assuming the ones
-- before it.
/--
error: could not prove that 'condJunk' is well defined assuming its conditions, unsolved obligations:
d : Nat
⊢ d ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if 0 < 10 / d]
def condJunk (d : Nat) : Nat := d

@[well_defined if [d ≠ 0, 0 < 10 / d]]
def condOk (d : Nat) : Nat := d

-- A use has to establish the conditions *and* that they are well defined (the failed check of
-- `condJunk` left `d ≠ 0` to its users).
/-- info: 3 ≠ 0 ∧ 0 < 10 / 3 : Prop -/
#guard_msgs in
#check well_defined% (condJunk 3)

-- A hypothesis of a definition is not a condition, but does the same job: a use cannot be written
-- without a proof of it, and proofs are not checked.
@[well_defined]
def divHyp (a b : Nat) (hb : b ≠ 0) : Nat := a / b

-- Conditions of conditions are followed up to `well_defined.maxConditionDepth` levels (8), then
-- the check fails instead of silently stopping. A condition that needs itself is an error as well.
opaque cyc (n : Nat) : Nat

set_option linter.wellDefined.trusted false in
declare_well_defined trusted (n : Nat) : cyc n if cyc n = 0

/--
error: checking that the condition
  cyc 0 = 0
is well defined depends on itself
-/
#guard_msgs in
#check well_defined% (cyc 0)

/-! ## 4. Finding the conditions of a term

Patterns are stored under the constant at their head. A term is matched against the patterns of
its head; if none matches, one instance projection is unfolded and the search starts again. -/

-- A tag on the function behind an instance covers the notation: `7 % 2` ~> `Nat.mod 7 2`.
declare_well_defined (x y : Nat) : Nat.mod x y if y ≠ 0

/--
info: 7 % 2 is well defined if
  2 ≠ 0
by the pattern
  fun x y ↦ x.mod y
after unfolding to
  Nat.mod 7 2
-/
#guard_msgs in
#well_defined_at (7 : Nat) % 2

-- Only *instances* are unfolded. An `abbrev` (or any other definition) around a tagged function is
-- a new head without a tag, so it is total: see part 8.
abbrev safeDivAlias (a b : Nat) : Nat := safeDiv a b

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (safeDivAlias 1 0)

-- The most specific matching pattern wins; the others are ignored. Here a pattern for every type
-- with a `Dv` instance, and a more specific one for `Int`.
class Dv (α : Type) where
  /-- A division. -/
  dv : α → α → α

instance : Dv Nat := ⟨fun a b => a / b⟩
instance : Dv Int := ⟨fun a _ => a⟩

-- The instance is a variable, so there is no value to check the pattern against: `trusted`.
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Type} [Dv α] [OfNat α 0] (a b : α) : Dv.dv a b if b ≠ 0

/--
info: Dv.dv 3 0 is well defined if
  0 ≠ 0
by the pattern
  fun {α} [Dv α] [OfNat α 0] a b ↦ Dv.dv a b
-/
#guard_msgs in
#well_defined_at Dv.dv (3 : Int) 0

-- At a concrete type there is a value (the body of the instance), so this one is checked. It
-- passes; the linter `linter.wellDefined.override` reports that conditions are being replaced.
/--
warning: the pattern
  fun a b ↦ Dv.dv a b
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  b ≠ 0
which they needed by the pattern
  fun {α} [Dv α] [OfNat α 0] a b ↦ Dv.dv a b

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
declare_well_defined (a b : Int) : Dv.dv a b if []

/--
info: Dv.dv 3 0 is well defined if
  True
by the pattern
  fun a b ↦ Dv.dv a b
-/
#guard_msgs in
#well_defined_at Dv.dv (3 : Int) 0

-- The same relaxation for `Nat` is also caught by the check: the body of that instance divides.
/--
warning: the pattern
  fun a b ↦ Dv.dv a b
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  b ≠ 0
which they needed by the pattern
  fun {α} [Dv α] [OfNat α 0] a b ↦ Dv.dv a b

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
---
error: could not prove that the pattern
  fun a b ↦ Dv.dv a b
is well defined assuming its conditions, unsolved obligations:
a b : Nat
⊢ b ≠ 0
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
local declare_well_defined (a b : Nat) : Dv.dv a b if []

-- "More specific" also means a literal instead of a variable. This is how to say once and for all
-- that one particular application is fine: the pattern is checked against `tbl 2 k = k / 2`. The
-- override linter is switched off because the override is the point.
def tbl (n k : Nat) : Nat := k / n

declare_well_defined (n k : Nat) : tbl n k if n ≠ 0

set_option linter.wellDefined.override false in
declare_well_defined (k : Nat) : tbl 2 k if []

/--
info: tbl 2 5 is well defined if
  True
by the pattern
  fun k ↦ tbl 2 k
-/
#guard_msgs in
#well_defined_at tbl 2 5

-- Equally specific patterns are combined: all their conditions apply. (For the identical pattern
-- there is a warning, since this is usually an accident.)
def myId (n : Nat) : Nat := n

declare_well_defined (n : Nat) : myId n if n ≠ 0

/--
warning: the pattern
  fun n ↦ myId n
already has other well-definedness conditions; all of them apply
-/
#guard_msgs in
declare_well_defined (n : Nat) : myId n if n < 10

/--
info: myId n is well defined if
  n ≠ 0
  n < 10
-/
#guard_msgs in
#well_defined myId

-- A pattern may cover fewer arguments than the term has. Patterns for `f x` and for `f x y` are
-- about different things (the function `f x`, and its value at `y`), so both apply.
def table (n : Nat) : Nat → Nat := fun k => k / (n + 1)

declare_well_defined (n : Nat) : table n if n ≠ 0
declare_well_defined (n k : Nat) : table n k if k < 10

/--
info: table 0 5 is well defined if
  5 < 10
  0 ≠ 0
by the patterns
  fun n k ↦ table n k
  fun n ↦ table n
-/
#guard_msgs in
#well_defined_at table 0 5

-- A pattern needs a constant at its head and has to mention all its variables.
/-- error: the head of the pattern must be a constant -/
#guard_msgs in
declare_well_defined (f : Nat → Nat) (a : Nat) : f a if a ≠ 0

/--
error: the variable 'b' does not occur in the pattern
  myId a
-/
#guard_msgs in
declare_well_defined (a b : Nat) : myId a if b ≠ 0

-- `local` and `scoped` work as for instances. For the attribute they apply to the *conditions*
-- only: outside the section, `localOnly` is an untagged definition, hence total (part 8).
section

@[local well_defined if n ≠ 0]
def localOnly (n : Nat) : Nat := 10 / n

/-- info: 0 ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (localOnly 0)

end

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (localOnly 0)

/-! ## 5. Functions: everywhere, unless delegated

A function that is passed around (not applied) could be called anywhere, so it has to be well
defined everywhere, unless the receiver says how much of it is needed. -/

@[well_defined if n ≠ 0]
def inv (n : Nat) : Nat := 10 / n

section

variable (l : List Nat) (b : Bool)

-- `List.map` has no tag here yet: its function argument is needed at every `n`. The same for a
-- partial application and for a `fun`.
/-- info: ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (l.map inv)

/-- info: ∀ (b : Nat), b ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (l.map (safeDiv 10))

/-- info: ∀ (x : Nat), x ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (l.map fun x => 10 / x)

-- This holds wherever a function occurs: in a branch, in a pair, as the result of a definition.
/-- info: b = true → ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (if b then inv else id)

/-- info: ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% ((1, inv) : Nat × (Nat → Nat))

end

/--
error: could not prove that 'returnsFun' is well defined assuming its conditions, unsolved obligations:
n a✝ : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def returnsFun (n : Nat) : Nat → Nat := fun k => k / n

-- For a point-free definition, the tag can name the hidden arguments and constrain them.
@[well_defined n if n ≠ 0]
def invAgain : Nat → Nat := inv

/-! ### Delegation: `DefinedAt`

The receiver's tag says where it needs its function argument, with `DefinedAt (f x)`. At a use,
`DefinedAt (f x)` is replaced by the conditions of the function that was passed. -/

-- The pattern is checked against the definition of `List.map`: the recursion applies `f` only to
-- elements of the list (the certificate `List.map.well_defined` lists the two obligations).
declare_well_defined {α β : Type} (f : α → β) (l : List α) : l.map f if ∀ x ∈ l, DefinedAt (f x)

section

variable (l : List Nat)

-- Now `inv` is only needed on the list.
/-- info: ∀ (x : Nat), x ∈ l → x ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (l.map inv)

-- A function that is total leaves `∀ x ∈ l, True`, which is dropped: no obligation.
/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (l.map fun x => x + 1)

end

-- Because the delegating condition is dropped when it becomes trivial, the tag has to guarantee
-- that it *holds* whenever the function is total. For `∀ x ∈ l, …` that is clear; for any other
-- shape, it is an obligation of the tag's check. Here it is false (`s` may be empty).
def NonemptyOn (s : List Nat) (p : Nat → Prop) : Prop := s ≠ [] ∧ ∀ x ∈ s, p x

opaque sumOver (f : Nat → Nat) (s : List Nat) : Nat

/--
error: could not prove that the pattern
  fun f s ↦ sumOver f s
is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
s : List Nat
⊢ NonemptyOn s fun x ↦ True
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
local declare_well_defined (f : Nat → Nat) (s : List Nat) :
  sumOver f s if NonemptyOn s fun x => DefinedAt (f x)

-- Delegation is per variable of the pattern. `both f g s` delegates `f` only, so passing `inv`
-- for both still needs it everywhere, through `g`.
opaque both (f g : Nat → Nat) (s : List Nat) : Nat

set_option linter.wellDefined.trusted false in
declare_well_defined trusted (f g : Nat → Nat) (s : List Nat) :
  both f g s if ∀ x ∈ s, DefinedAt (f x)

section

variable (s : List Nat)

/-- info: ∀ (x : Nat), x ∈ s → x ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (both inv id s)

/-- info: ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (both inv inv s)

end

-- A condition may also use the function itself, where a `DefinedAt` guards it. The core mirror
-- tags `∃ x, p x` this way (untagged, it is a binder like `∀`, see §2): `p` is well defined
-- everywhere, or it is well defined and true at some `x`. Either way the truth value of the
-- statement does not depend on a junk value.
section

set_option linter.wellDefined.trusted false in
local declare_well_defined trusted {α : Sort _} (p : α → Prop) :
  Exists p if (∀ x, DefinedAt (p x)) ∨ ∃ x, DefinedAt (p x) ∧ p x

/-- info: (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 5 : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, 10 / m = 5)

-- A false `∃` has no witness, so its body must be well defined everywhere. This one is false
-- only because `10 / 0 = 0`: it cannot be certified.
/-- info: (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 11 : Prop -/
#guard_msgs in
#check well_defined% (¬∃ m : Nat, 10 / m = 11)

-- The conditions that replace `DefinedAt (p x)` leave out what follows directly from the guards
-- in `p x` (or from the hypotheses around the `∃`). What is left here is `(∀ x, True) ∨ …`,
-- which is dropped like a delegation that became trivial.
/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, m ≠ 0 ∧ 10 / m = 5)

end

/-! ### Function parameters of a definition

The same `DefinedAt (f x)` in the conditions of a *definition* constrains its parameter `f`: the
body may then apply `f` only where the conditions allow it. -/

@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def sumBelow (f : Nat → Nat) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => f k + sumBelow f k

-- Applying `f` outside the stated domain is an open obligation `DefinedAt (f n)`. It can only be
-- proven from the conditions: `DefinedAt` is opaque, so no tactic can unfold it.
/--
error: could not prove that 'sumUpTo' is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
n : Nat
h_wd : ∀ (m : Nat), m < n → DefinedAt (f m)
⊢ DefinedAt (f n)
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def sumUpTo (f : Nat → Nat) (n : Nat) : Nat := f n + sumBelow f n

-- Passing `f` on to a receiver that does not delegate needs it everywhere.
/--
error: could not prove that 'passOn' is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
n : Nat
h_wd : ∀ (m : Nat), m < n → DefinedAt (f m)
a✝ : Nat
⊢ DefinedAt (f a✝)
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def passOn (f : Nat → Nat) (n : Nat) : Nat := id f 0

-- Passing it on to one that delegates is fine if the domains fit (`grind` proves it here).
@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def mapBelow (f : Nat → Nat) (n : Nat) : List Nat := (List.range n).map f

-- A function parameter that the conditions do not constrain is assumed to be total: the body may
-- apply it anywhere, and a use has to pass a function that is well defined everywhere.
@[well_defined]
def applyAt (f : Nat → Nat) (n : Nat) : Nat := f n

/-- info: ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (applyAt inv 3)

-- At a use, the conditions of the function passed are inserted.
/-- info: ∀ (m : Nat), m < 5 → m ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (sumBelow inv 5)

-- `DefinedAt t` is about the term `t`, so several arguments need nothing special ...
@[well_defined if ∀ a b, b ≤ a → DefinedAt (f a b)]
def gaps (f : Nat → Nat → Nat) (n : Nat) : Nat := f (n + 1) n

/-- info: ∀ (a b : Nat), b ≤ a → b ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (gaps safeDiv 3)

-- ... and `DefinedAt (f 1)` asks for the *function* `f 1`, i.e. for `f 1 b` at every `b`.
@[well_defined if DefinedAt (f 1)]
def partialApp (f : Nat → Nat → Nat) : Nat := f 1 0

/-- info: ∀ (b : Nat), b ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (partialApp safeDiv)

/-! ### Applied functions are checked at the point

When a function-valued term is applied, the checker pushes the argument inside where it knows
how, so that the functions are only needed at that point. -/

section

variable (n m : Nat)

local instance : Mul (Nat → Nat) := ⟨fun f g x => f x * g x⟩

-- Composition, a pointwise operation (through its instance), a branch, a `let`.
/-- info: n + 1 ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% ((inv ∘ (· + 1)) n)

/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% ((inv * inv) n)

/-- info: n ≠ 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% ((if n ≠ 0 then fun k => k / n else fun k => k) m)

/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% ((let g := inv; g) n)

-- It does not look inside other functions: `id inv` is `inv` passed to `id`.
/-- info: ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (id inv n)

end

/-! ## 6. Recursion and declarations without a body -/

-- The conditions are registered *before* the check, so a recursive call is a use like any other:
-- it has to establish the conditions at its arguments. The body is taken from the unfolding
-- equation, where the recursive calls are visible (also for well-founded recursion).
@[well_defined if b ≠ 0]
def sumDivs (n b : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k / b + sumDivs k b

-- A condition that the recursion does not preserve is rejected: `countdown 1` calls `countdown 0`.
/--
error: could not prove that 'countdown' is well defined assuming its conditions, unsolved obligations:
n : Nat
h_wd : n ≠ 0
k : Nat
h : n = k.succ
⊢ k ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if n ≠ 0]
def countdown (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countdown k

-- Overlapping arms: in `_ :: l` the recursive call needs `l ≠ []`, which holds only because the
-- arm `[a]` did not match. Point-free, so the tag names the argument.
@[well_defined l if l ≠ []]
def lastOf : List Nat → Nat
  | [a] => a
  | _ :: l => lastOf l
  | [] => 0

/--
info: lastOf.well_defined (l : List Nat) (h_wd : l ≠ []) (head✝ : Nat) (l✝ : List Nat) (h : l = head✝ :: l✝) :
  (l✝ = [] → False) → l✝ ≠ []
-/
#guard_msgs in
#check lastOf.well_defined

-- Mutual recursion: a partner has no conditions until it is tagged, and would silently count as
-- total. That is an error; declare the partner's conditions first (`trusted`, its own tag below
-- checks them).
mutual
def ev (n : Nat) : Bool := match n with
  | 0 => true
  | k + 1 => od k
def od (n : Nat) : Bool := match n with
  | 0 => false
  | k + 1 => ev k
end

/--
error: the value of 'ev' uses 'od' of the same mutual block, which has no well-definedness conditions yet; declare them first with `declare_well_defined trusted`, then tag 'ev' with `attribute [well_defined …] ev`
-/
#guard_msgs in
attribute [well_defined if n ≤ 100] ev

set_option linter.wellDefined.trusted false in
declare_well_defined trusted (n : Nat) : od n if n ≤ 100

attribute [well_defined if n ≤ 100] ev
attribute [well_defined if n ≤ 100] od

-- An `opaque` with a body and a `partial def` are checked against that body. (A `partial def` has
-- to be tagged afterwards, with `attribute [well_defined …]`: its body is not there yet while it is
-- being declared.)
/--
error: could not prove that 'hidden' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
opaque hidden (n : Nat) : Nat := 10 / n

-- An `axiom`, an `opaque` without body and a constructor have no value: the tag is their
-- definition of "meaningful", and only its type and conditions are checked.
@[well_defined if n ≠ 0]
axiom oracle (n : Nat) : Nat

structure PosNat where
  /-- The value. -/
  val : Nat

attribute [well_defined if val ≠ 0] PosNat.mk

/-- info: 0 ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (PosNat.mk 0).val

/-! ## 7. Proving the obligations

Each obligation is a goal in its full context. `wd_discharger` (which is `grind`) is tried on each
one; the tactic after `by` then gets all goals that are left, like `decreasing_by`. -/

def Good (b : Nat) : Prop := b ≠ 0

-- `grind` does not unfold `Good`. The conditions are in the context as `h_wd`.
/--
error: could not prove that 'goodDiv' is well defined assuming its conditions, unsolved obligations:
a b : Nat
h_wd : Good b
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if Good b]
def goodDiv (a b : Nat) : Nat := a / b

@[well_defined if Good b by exact h_wd]
def goodDiv' (a b : Nat) : Nat := a / b

-- Several conditions are `h_wd_1`, `h_wd_2`, …; `autoDischarge false` hands every goal to `by`.
set_option well_defined.autoDischarge false in
@[well_defined if [b ≠ 0, b ≤ a] by
  · exact h_wd_2
  · exact h_wd_1]
def subDiv (a b : Nat) : Nat := (a - b) / b

-- A tactic with nothing to do is reported, so stale proofs do not pile up.
/-- warning: all obligations were discharged automatically, the tactic is unused -/
#guard_msgs in
@[well_defined if b ≠ 0 by simp]
def tacticUnused (a b : Nat) : Nat := a / b

-- `sorry` is accepted from *you* (with the usual warning, and visible in `#print axioms`) ...
/-- warning: declaration uses `sorry` -/
#guard_msgs in
@[well_defined if Good b by sorry]
def sorryDiv (a b : Nat) : Nat := a / b

/-- info: 'sorryDiv.well_defined' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms sorryDiv.well_defined

-- ... but a failing tactic adds no certificate, also when the failure is in a nested `by`, which
-- Lean would normally log and then admit.
/--
error: unsolved goals
n : Nat
⊢ False
---
error: the tactic proving that 'tacticFails' is well defined reported errors; no certificate was added
-/
#guard_msgs in
@[well_defined by exact (by simp)]
def tacticFails (n : Nat) : Nat := 1 / (n - n)

/-- error: Unknown constant `tacticFails.well_defined` -/
#guard_msgs in
#check @tacticFails.well_defined

-- A theorem is tagged after the fact in the same way. A declaration can be tagged once.
theorem goodDiv_le (a b : Nat) (h : Good b) : a / b ≤ a := Nat.div_le_self _ _

attribute [well_defined by exact h] goodDiv_le

/--
error: cannot generate the certificate 'safeDiv.well_defined': a declaration with this name already exists (is 'safeDiv' already tagged `@[well_defined]`?)
-/
#guard_msgs in
attribute [well_defined if b ≠ 0] safeDiv

/-! ## 8. What a passing check does not tell you

A certificate says: assuming every tag involved, this declaration uses tagged terms only inside
their stated domains. The following cases all *pass*, and each shows a limit of that sentence. -/

/-! ### An untagged definition is total -/

def junky (x : Nat) : Nat := 10 / x

-- Nothing is known about `junky`, so nothing is asked: the check passes, and the certificate is
-- `True`. The linter `linter.wellDefined.usesUntagged` says what the check passed over: the
-- untagged definitions of the project whose own definitions use terms that have conditions.
/--
warning: 'usesJunky' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  junky
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
theorem usesJunky : junky 0 = 0 := rfl

/-- info: usesJunky.well_defined : True -/
#guard_msgs in
#check usesJunky.well_defined

-- At the definition itself, the linter `linter.wellDefined.untagged` warns: an untagged definition
-- that directly uses terms whose tag has conditions, whether or not they hold there. (It runs at
-- the end of the file; `lintUntaggedNow` runs it here. It is switched off for the rest of this
-- file.)
section

set_option linter.wellDefined.untagged true

def flagged (x : Nat) : Nat := 10 / x
def flaggedOne : Nat := 1 / 1

-- Not flagged: `viaFlagged` uses only the untagged `flagged`. This linter is not transitive, it
-- relies on `flagged` being fixed where it is declared.
def viaFlagged (x : Nat) : Nat := flagged x

-- Not flagged: nothing with conditions. `checkedOne` is tagged without conditions, so it is
-- checked and total, and using it needs no tag. Only definitions that use terms with conditions
-- need one: where the linter is silent, "untagged, hence total" is justified.
def plainOne : Nat := 1

@[well_defined]
def checkedOne : Nat := 1 / 1

def viaChecked : Nat := checkedOne + plainOne

/--
warning: 'flagged' has no `well_defined` tag, but its definition uses terms that have conditions:
  10 / x
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'flaggedOne' has no `well_defined` tag, but its definition uses terms that have conditions:
  1 / 1
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
-/
#guard_msgs in
run_cmd lintUntaggedNow

end

-- The linter at the use does follow such chains: it names `flagged`, not `viaFlagged`.
/--
warning: 'usesVia' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  flagged
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
theorem usesVia : viaFlagged 0 = 0 := rfl

-- The same hole, less visible: an alias, a `where` helper, a `local` tag outside its section. All
-- are reported in the same way.
/--
warning: 'usesAlias' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  safeDivAlias
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
theorem usesAlias : safeDivAlias 1 0 = 0 := rfl

/--
warning: 'withHelper' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  withHelper.go
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
def withHelper (n : Nat) : Nat := go n
where go (m : Nat) : Nat := 10 / m

/--
warning: 'usesLocal' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  localOnly
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
theorem usesLocal : localOnly 0 = 0 := rfl

-- What neither linter sees: untagged definitions of other libraries (core, Mathlib), which are not
-- compiled with them. `scripts/mirror.py untagged` reports the same for those: the untagged
-- definitions that directly use terms with conditions. Neither sees a junk value that is not
-- written with such a term (`if x = 0 then 0 else …`): that is a matter of reviewing the library.

/-! ### A check is about consistency, not honesty -/

-- `Nat.div` has no tag, so this claim cannot be contradicted. The check passes.
def myDiv (a b : Nat) : Nat := Nat.div a b

declare_well_defined (a b : Nat) : myDiv a b if []

-- A more specific pattern *replaces* the general one. The check catches a dropped condition only
-- if the value of the specific pattern is visible and uses tagged terms (the `Dv Nat` example in
-- part 4). Here there is nothing to check against, so the general condition `b ≠ 0` is gone at
-- `b := 0` of all places. The linter `linter.wellDefined.override` is the safety net: it reports
-- every pattern that takes conditions away from terms that needed them, whether it is checked or
-- not. It also sees a tag of notation hiding the tag of the function behind the instance, and a
-- general tag declared after its exception.
/--
warning: the pattern
  fun {α} [Dv α] [OfNat α 0] a ↦ Dv.dv a 0
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  0 ≠ 0
which they needed by the pattern
  fun {α} [Dv α] [OfNat α 0] a b ↦ Dv.dv a b

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Type} [Dv α] [OfNat α 0] (a : α) : Dv.dv a 0 if []

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (Dv.dv (3 : Nat) 0)

/-! ### Instances -/

-- An instance is a definition of the operations of its class. Untagged, they are total.
structure Foo where
  /-- The value. -/
  v : Nat

instance : Div Foo := ⟨fun a b => ⟨a.v / b.v⟩⟩

section

variable (x y : Foo)

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (x / y)

-- The fix is a pattern for the notation at this type; it is checked against the instance's body.
declare_well_defined (x y : Foo) : x / y if y.v ≠ 0

/-- info: y.v ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (x / y)

end

-- A definition over a class is checked as stated. `a / b` for an arbitrary `[Div α]` has no
-- pattern, so the check passes, and says nothing about `α := Nat`. The linter
-- `linter.wellDefined.genericInstance` points this out.
/--
warning: 'genericDiv' uses
  a / b
at an instance that is a variable, to which no pattern applies, while there are patterns for other instances: the check does not cover the instances of 'genericDiv' at which these operations have conditions. Tag the operation for the class, or restrict the definition.

Note: This linter can be disabled with `set_option linter.wellDefined.genericInstance false`
-/
#guard_msgs in
@[well_defined]
def genericDiv {α : Type} [Div α] (a b : α) : α := a / b

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (genericDiv (1 : Nat) 0)

-- Instance arguments and proofs are never visited.
class Size (α : Type) where
  /-- A size. -/
  size : Nat

def sizeOf' (α : Type) [Size α] : Nat := Size.size α

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (@sizeOf' Bool ⟨10 / 0⟩)

/-! ### Switches that trust instead of checking -/

-- `trusted` on a pattern, `well_defined.checkValues false` on a definition: both register the
-- conditions without checking that they cover the value. Each has a linter that says so.
/--
warning: the conditions of the pattern
  fun n ↦ n.pred
are trusted: they are not checked to make it well defined

Note: This linter can be disabled with `set_option linter.wellDefined.trusted false`
-/
#guard_msgs in
declare_well_defined trusted (n : Nat) : Nat.pred n if 0 < n

/--
warning: 'unchecked' is tagged `@[well_defined]` without checking that its conditions make its value well defined (`well_defined.checkValues` is `false`)

Note: This linter can be disabled with `set_option linter.wellDefined.uncheckedValue false`
-/
#guard_msgs in
set_option well_defined.checkValues false in
@[well_defined]
def unchecked (a b : Nat) : Nat := a / b

-- A pattern without a value to check (a class operation at a variable instance, a structure
-- projection, an axiom) is trusted by necessity; the linter asks to mark it `trusted`.
/--
warning: the pattern
  fun {α} [Mul α] a b ↦ a * b
has no value to check (its head is an operation of a class at an instance that cannot be unfolded, a structure projection or an axiom): its conditions are trusted. Mark it `trusted`.

Note: This linter can be disabled with `set_option linter.wellDefined.trusted false`
-/
#guard_msgs in
local declare_well_defined {α : Type} [Mul α] (a b : α) : a * b if []
