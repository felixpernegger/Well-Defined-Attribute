module

public import WellDefined
public import Mathlib

/-!
# Playground: the well-definedness library by example

Run `lake env lean Playground.lean` or open it in the editor and read the infoview.

1. Patterns for other modules: `declare_well_defined … if …`
2. Inspecting conditions: `#well_defined`, `#well_defined_at`, `well_defined%`
3. The attribute: `@[well_defined if …]` defines the conditions *and* checks them
4. Theorems and statements: `@[well_defined]` checks the statement
5. Proving obligations: the discharger, `by`, extending the discharger
6. What the checker understands: `∧`, `∨`, `if`, `match`, recursion, `∘`, functions as arguments
7. `DefinedAt` on function parameters
8. Options and the linters
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

open WellDefined

/-! ## 1. Patterns: `declare_well_defined (xs) : pattern if [conditions]`

A pattern says where a function of another module (Mathlib, core) is well defined, i.e. where it
does not return a junk value. It is checked like the attribute of section 3: the conditions must
be well defined and make the value well defined (the definition at the head of the pattern, or the
instance projections at its head unfolded down to the body of the instance); `… by tac` proves what
the discharger does not. `declare_well_defined trusted …` skips the check, with a linter warning;
a pattern without a value to check (an operation of a class, for all its instances) has to be
`trusted`. -/

declare_well_defined (a b : ℕ) : a / b if [b ≠ 0]

-- A single condition does not need brackets.
declare_well_defined (a b : ℕ) : a - b if b ≤ a

-- Patterns may be generic: one declaration covers every division ring (`ℚ`, `ℝ`, `ℂ`, fields …).
-- There is no value to check it against (the instance is a variable), so it is `trusted`.
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Type*} [DivisionRing α] (a b : α) : a / b if b ≠ 0

-- Any function application can be a pattern.
declare_well_defined (x : ℝ) : Real.log x if 0 < x
declare_well_defined (x : ℝ) : Real.sqrt x if 0 ≤ x

-- Patterns are matched through instances: a pattern on `Nat.mod` also covers `a % b`
-- (`a % b` ~> `Mod.mod a b` ~> `Nat.mod a b`).
declare_well_defined (x y : ℕ) : Nat.mod x y if y ≠ 0

-- `local` (and `scoped`) patterns. Here also: the most specific pattern wins (the type `ℕ` is
-- more specific than the type variable `α`). The linter `linter.wellDefined.override` warns at the
-- second pattern, since terms `a ^ n` in `ℕ` no longer need `a ≠ 0`.
section
set_option linter.wellDefined.trusted false in
local declare_well_defined trusted {α : Type} [HPow α ℕ α] [OfNat α 0] (a : α) (n : ℕ) :
  a ^ n if a ≠ 0
local declare_well_defined (a n : ℕ) : a ^ n if 0 < a

variable (n k : ℕ) (m : ℤ)
#well_defined_at n ^ k   -- `0 < n`
#well_defined_at m ^ k   -- `m ≠ 0`
end

-- Outside the section the local patterns are gone.
#well_defined_at (2 : ℕ) ^ 3

-- Equally specific patterns are combined, with a warning if the conditions differ.
def myId (n : ℕ) : ℕ := n
declare_well_defined (n : ℕ) : myId n if n ≠ 0
declare_well_defined (n : ℕ) : myId n if n < 10
#well_defined myId

/-! ## 2. Inspecting conditions -/

section
variable (n : ℕ) (x y : ℝ) (q : ℚ) (m k : ℤ)

-- `#well_defined_at e`: the conditions of a term (its head symbol) and the pattern used.
#well_defined_at (10 : ℕ) / 3
#well_defined_at x / y        -- the generic `DivisionRing` pattern
#well_defined_at q / 2
#well_defined_at Real.log (x ^ 2 + 1)
#well_defined_at n - 1
#well_defined_at n % 2        -- after unfolding to `Nat.mod n 2`

-- No pattern matches: `ℤ` is not a division ring, and `-` on `ℝ` has no conditions.
#well_defined_at m / k
#well_defined_at x - y
end

-- `well_defined% e` is the proposition that `e` is well defined; use it in your own statements.
example : well_defined% ((6 : ℕ) / 3) := by decide
example (b : ℕ) (h : well_defined% (10 / b)) : 0 < b := Nat.pos_of_ne_zero h

/-! ## 3. The attribute `@[well_defined if …]` (for declarations of the current file)

The tag does two things at once:
1. it *defines* the conditions of the definition: uses have to establish them, and they are
   exactly what the tag says (they only have to be sufficient, not necessary);
2. it *checks* that the definition is well defined assuming them: the types of its parameters,
   its result type, the conditions themselves and its value. On success, the certificate
   `foo.well_defined` is added. -/

-- `a / b` needs `b ≠ 0`, which is the condition: checked by `grind`.
@[well_defined if b ≠ 0]
def safeDiv (a b : ℕ) : ℕ := a / b

#well_defined safeDiv
#check safeDiv.well_defined

-- `n - 1` needs `1 ≤ n`, which follows from `n ≠ 0`.
@[well_defined if n ≠ 0]
def subOne (n : ℕ) : ℕ := n - 1

-- Several conditions; a condition may use the previous ones (`a - b` needs `b ≤ a`).
@[well_defined if [b ≤ a, 0 < a - b]]
def gap (a b : ℕ) : ℕ := a - b

-- Conditions that do not cover the value are rejected (they stay registered, so uses still
-- have to establish them).
/--
error: could not prove that 'uncovered' is well defined assuming its conditions, unsolved obligations:
a : ℕ
h_wd : a < 100
b : ℕ
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if a < 100]
def uncovered (a b : ℕ) : ℕ := a / b

@[well_defined if y ≤ x]
def a (x y : ℕ) := x - y

-- `#well_defined_obligations foo` shows when `foo` is well defined, in terms of its parameters:
-- for a definition, the conditions of its tag (`uncovered`: `a < 100`; that they do not cover its
-- value is reported by its check), for a theorem, the obligations of its statement. Arguments may
-- be supplied.
#well_defined_obligations a          -- `a x y` if `y ≤ x`
#well_defined_obligations a 1        -- `a 1 y` if `y ≤ 1`
#well_defined_obligations uncovered

-- `@[well_defined]` without conditions: always well defined, which is checked.
@[well_defined]
def guardedDiv (a b : ℕ) : ℕ := if b = 0 then 0 else a / b

#well_defined guardedDiv

-- Untagged definitions are treated as always well defined (only their arguments are checked at
-- uses), but `#well_defined` says that nothing is known.
def triple (n : ℕ) : ℕ := 3 * n

#well_defined triple

-- Point-free definitions: name the explicit arguments (`_` skips one). (`grind` does not prove
-- the cast `(n : ℚ) ≠ 0`, hence the `by`; see section 5.)
@[well_defined n if n ≠ 0 by exact_mod_cast h_wd]
def recip : ℕ → ℚ := fun n => 1 / n

@[well_defined _ d if d ≠ 0]
def divBy : ℕ → ℕ → ℕ := Nat.div

#well_defined recip
#well_defined divBy

-- `local` attributes work as usual (for the conditions; the check is done once).
section
@[local well_defined if n ≠ 0]
def localOnly (n : ℕ) : ℕ := n
#well_defined localOnly
end
#well_defined localOnly

-- Declarations of other modules cannot be tagged (use `declare_well_defined`):
-- `attribute [well_defined if n ≠ 0] Nat.succ` fails.

/-! ## 4. Theorems and statements

On a theorem, `@[well_defined]` checks the statement (not the proof): the types of the
parameters and the result type, left to right, where each may only assume the hypotheses before
it (and guards like `∧`, `→`, `if` inside it). -/

@[well_defined]
theorem div_mul_le (a b : ℕ) (hb : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b

#check div_mul_le.well_defined

-- Junk is found: here `b = 0` is allowed.
/--
error: could not prove that 'div_mul_le'' is well defined assuming its conditions, unsolved obligations:
a b : ℕ
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations div_mul_le'` shows what is missing)
-/
#guard_msgs in
@[well_defined]
theorem div_mul_le' (a b : ℕ) : a / b * b ≤ a := Nat.div_mul_le_self a b

-- The order of hypotheses matters: a hypothesis may only use the earlier ones.
theorem badOrder (a b : ℕ) (h : a / b = 1) (hb : b ≠ 0) : True := trivial

#well_defined_obligations badOrder

-- Uses of tagged definitions have to establish their conditions.
@[well_defined]
theorem safeDiv_le (a b : ℕ) (hb : 0 < b) : safeDiv a b ≤ a := Nat.div_le_self a b

-- Conjectures stated as definitions `def X : Prop := …`: the value (the statement) is checked.
@[well_defined]
def silly : Prop := ∀ n : ℕ, 1 < n → n = n / 2 + (n - n / 2)

/-! ## 5. Proving obligations

The discharger `wd_discharger` (`grind`) is tried on every obligation. The remaining ones are
proven by the tactic after `by`, like `decreasing_by`: it runs on all remaining goals, which live
in the context in which they arise (the conditions are `h_wd`, or `h_wd_1`, `h_wd_2`, … for
several). -/

def Good (b : ℕ) : Prop := b ≠ 0

-- `b ≠ 0` is not literally a condition, but `exact h_wd` proves it; the certificate records it.
@[well_defined if Good b by exact h_wd]
def goodDiv (a b : ℕ) : ℕ := a / b

#check goodDiv.well_defined

-- Several remaining goals; switch the discharger off to prove everything by hand.
set_option well_defined.autoDischarge false in
@[well_defined if [b ≠ 0, b ≤ a] by
  · exact h_wd_2
  · exact h_wd_1]
def subDiv (a b : ℕ) : ℕ := (a - b) / b

-- Tagging after the fact, e.g. when the proof needs lemmas about the definition itself.
def Pos (n : ℕ) : Prop := 0 < n
def posDiv (a b : ℕ) : ℕ := a / b
theorem Pos.ne_zero {n : ℕ} (h : Pos n) : n ≠ 0 := Nat.pos_iff_ne_zero.mp h
attribute [well_defined if Pos b by exact h_wd.ne_zero] posDiv

-- `sorry` for evidently true but hard obligations (it shows up in `#print axioms`).
@[well_defined if Good b by sorry]
def sorryDiv (a b : ℕ) : ℕ := a / b

#print axioms sorryDiv.well_defined

-- The discharger is plain `grind`; what it misses is proven explicitly.
theorem pos_div (a b : ℕ) (h : Pos b) : a / b ≤ a := Nat.div_le_self _ _

-- `attribute [well_defined] pos_div` fails here: `grind` does not unfold `Pos`.
attribute [well_defined by exact Pos.ne_zero ‹_›] pos_div

/-! ## 6. What the checker understands -/

-- `∧`: the right side may assume the left one. `∨`: the right side may assume the left is false.
@[well_defined] def and_ok (a b : ℕ) : Prop := b ≠ 0 ∧ a / b ≤ a
@[well_defined] def or_ok (a b : ℕ) : Prop := b = 0 ∨ a / b ≤ a
/--
error: could not prove that 'or_bad' is well defined assuming its conditions, unsolved obligations:
a b : ℕ
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined] def or_bad (a b : ℕ) : Prop := a / b ≤ a ∨ b = 0

-- `if` / `dite` / `bif`: each branch knows its condition.
@[well_defined] def ite_ok (a b : ℕ) : ℕ := if h : b = 0 then 0 else a / b

-- `match`: each alternative knows its pattern.
@[well_defined]
def match_ok (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => 10 / n

-- Recursive calls are checked against the definition's own conditions.
@[well_defined if b ≠ 0]
def sumDivs (n b : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => k / b + sumDivs k b

-- Untagged definitions are always well defined: at uses, only their arguments are checked ...
def junky (x : ℕ) : ℕ := 10 / x
theorem uses_junky (x : ℕ) : junky x ≤ 10 := Nat.div_le_self _ _
#well_defined_obligations uses_junky   -- always well defined, with a warning about `junky`
-- ... so `#well_defined_obligations` (like the linters of section 8) warns that parts of `junky`
-- are tagged: tag it to check its body.
#well_defined_obligations junky

-- Functions passed as arguments must be well defined everywhere (they are eta-expanded) ...
theorem map_bad (l : List ℕ) : (l.map (10 / ·)).length = l.length := List.length_map ..
#well_defined_obligations map_bad

-- ... unless the pattern of the consumer says where it needs them, with `DefinedAt (f x)`.
declare_well_defined {α β : Type} (f : α → β) (l : List α) : l.map f if ∀ x ∈ l, DefinedAt (f x)

theorem map_ok : ([1, 2].map (10 / ·)).length = 2 := rfl
#well_defined_obligations map_ok

-- Applied compositions are checked pointwise.
@[well_defined]
theorem comp_ok (b : ℕ) (hb : b ≠ 0) : ((· / b) ∘ (· + 1)) 3 = 4 / b := rfl

-- The conditions themselves have to be well defined (each may assume the previous ones).
@[well_defined if [d ≠ 0, 0 < 10 / d]]
def goodCond (d : ℕ) : ℕ := d

-- Types are checked too, before any condition is established.
/--
error: could not prove that 'dep' is well defined assuming its conditions, unsolved obligations:
n : ℕ
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined] def dep (n : ℕ) : Fin (10 / n + 1) := 0

/-! ## 7. `DefinedAt` on function parameters

The conditions of a definition may constrain a function parameter `f` with `DefinedAt (f x)`: the
value may then only apply `f` where this holds, and uses replace `DefinedAt (f x)` by the
conditions of the function passed. Unconstrained function parameters are assumed to be total.
`DefinedAt t` is about the expression `t`, so functions of several arguments need no uncurrying:
`DefinedAt (f a b)` (and for consumers, `declare_well_defined … : g f if ∀ a b, DefinedAt (f a b)`).
-/

@[well_defined if ∀ x ∈ s, DefinedAt (f x)]
def InjOn' {α β : Type*} (f : α → β) (s : Set α) : Prop :=
  ∀ ⦃x₁ : α⦄, x₁ ∈ s → ∀ ⦃x₂ : α⦄, x₂ ∈ s → f x₁ = f x₂ → x₁ = x₂

-- `Real.sqrt` is only well defined on `[0, ∞)`, which is all that `InjOn'` needs here ...
@[well_defined]
theorem sqrt_injOn : InjOn' Real.sqrt (Set.Ici 0) := fun _ hx _ hy h => (Real.sqrt_inj hx hy).1 h

-- ... while `Set.InjOn` (untagged) needs it everywhere.
#well_defined_obligations Set.InjOn
theorem sqrt_injOn' : Set.InjOn Real.sqrt (Set.Ici 0) := fun _ hx _ hy h => (Real.sqrt_inj hx hy).1 h
#well_defined_obligations sqrt_injOn'

-- The value may only apply `f` inside the stated domain: the obligations `DefinedAt (f x₁)`,
-- `DefinedAt (f x₂)` follow from the condition (and `x₁ ∈ s`, `x₂ ∈ s`), so nothing else is listed.
#well_defined_obligations InjOn'

-- A binary function parameter: `Nat.sub` passed for `f` needs `b ≤ a` where `f a b` is used.
@[well_defined if ∀ a b, b ≤ a → DefinedAt (f a b)]
def gaps (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := f (n + 1) n
#well_defined_obligations gaps

/-! ## 8. Options and the linters -/

-- `well_defined.checkValues false`: the value is not checked, so the conditions are trusted to
-- cover it. The linter `linter.wellDefined.uncheckedValue` warns about this.
set_option well_defined.checkValues false in
@[well_defined]
def trusted (a b : ℕ) : ℕ := a / b

-- `well_defined.autoDischarge false` (see above) and `well_defined.maxConditionDepth` (how
-- deeply conditions of conditions are checked, default 8) are rarely needed.

-- `linter.wellDefined.untagged`: a definition without tag is always well defined (its uses need
-- nothing). At the end of the file, the linter warns about each definition that is still untagged
-- but directly uses terms whose tag has conditions (here `x - y`; a term tagged without
-- conditions does not count, so only definitions using terms with conditions need a tag). It is
-- not transitive: uses of untagged definitions do not count. (It also warns about `junky`.)
-- `linter.wellDefined.usesUntagged` is the other side: a declaration tagged `@[well_defined]`
-- that relies on such a definition (directly or through other untagged ones) gets a warning that
-- its check does not cover it.
def a' (x y : ℕ) := x - y

#well_defined_obligations a'   -- always well defined, with a warning: it uses `x - y`
