module

public import WellDefined

/-!
# Playground: the `well_defined` attribute by example

Every function in Lean is total, so an operation that mathematics defines only partially returns a
*junk value* everywhere else: `10 / 0 = 0` and `2 - 5 = 0` in `Nat`, and in Mathlib
`Real.log 0 = 0` or `sSup ∅ = 0`. A statement can then be true for the wrong reason, or say
something other than what its author meant, and nothing in Lean points it out.

This library lets Lean check that a statement uses such operations only where they are meaningful.

* A **tag** records where a function is meaningful: `a / b if b ≠ 0`.
* The **check** of a declaration collects what the tagged terms in it need, its *obligations*, and
  proves them from what is known at the place where each term occurs.
* A check that passes adds a **certificate**: the theorem `foo.well_defined`, verified by the
  kernel like any other theorem.

## How to read this file

Open it in the editor, or run `lake env lean Playground.lean`. It does not import Mathlib and
checks in a few seconds. The comment above each `#guard_msgs in` is the message that Lean prints
for the command below it. The file does not compile if a message differs, so what you read is what
Lean says. Change an example and see what happens.

1. Junk values
2. Tags: where an operation is meaningful
3. Checking a theorem
4. What is known where: hypotheses and guards
5. Definitions with conditions
6. Proving obligations
7. Tagging functions of other libraries
8. Functions as arguments
9. What a passing check does not say
10. Summary
-/

@[expose] public section

set_option linter.unusedVariables false
set_option pp.unicode.fun true

open WellDefined

/-! ## 1. Junk values -/

-- Division by zero and subtraction below zero are not errors. They return `0`.
example : (10 : Nat) / 0 = 0 := rfl
example : (2 : Nat) - 5 = 0 := rfl

-- Statements inherit this. Is there a natural number `n` with `10 / n = 0`? Lean says yes: `0`.
theorem junk_witness : ∃ n : Nat, 10 / n = 0 := ⟨0, rfl⟩

-- This one looks harmless. But it also holds for `b = 0`, where it says nothing about division.
theorem div_mul_le' (a b : Nat) : a / b * b ≤ a := Nat.div_mul_le_self a b

/-! ## 2. Tags: where an operation is meaningful

`declare_well_defined (variables) : term if condition` tags a term with the condition under which
it is meaningful. The repository ships such tags for core and Mathlib (`WellDefinedMathlib/`).
This file declares the few it needs itself, so that everything is in one place. -/

declare_well_defined (a b : Nat) : a / b if b ≠ 0
declare_well_defined (a b : Nat) : a - b if b ≤ a

-- `#well_defined_at e` shows the conditions of the operation at the head of `e`.
/--
info: 10 / 3 is well defined if
  3 ≠ 0
by the pattern
  fun a b ↦ a / b
-/
#guard_msgs in
#well_defined_at (10 : Nat) / 3

section

variable (n k : Nat)

-- `well_defined% e` is the proposition "`e` is well defined": the conditions of all its parts,
-- inside out. Here `n - k` needs `k ≤ n`, and then the division needs `n - k ≠ 0`.
/-- info: k ≤ n ∧ n - k ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (10 / (n - k))

-- A term without tagged operations needs nothing.
/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (n + 2 * k)

end

-- It is an ordinary proposition, so it can be proven, or used as a hypothesis.
example : well_defined% ((6 : Nat) / 3) := by decide
example (b : Nat) (h : well_defined% (10 / b)) : 0 < b := Nat.pos_of_ne_zero h

/-! ## 3. Checking a theorem

`@[well_defined]` on a theorem checks its *statement*: every tagged term in it must be used where
its conditions hold. -/

-- `a / b` needs `b ≠ 0`, and `hb` says so. The check passes ...
@[well_defined]
theorem div_mul_le (a b : Nat) (hb : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b

-- ... and adds the certificate: under the hypotheses of the theorem, the obligation holds.
/-- info: div_mul_le.well_defined (a b : Nat) (hb : b ≠ 0) : b ≠ 0 -/
#guard_msgs in
#check div_mul_le.well_defined

-- The version from section 1 has no such hypothesis. The check fails and shows what is missing.
-- (`attribute [well_defined] foo` tags a declaration after the fact. The theorem itself is
-- untouched by a failing check; it only gets no certificate.)
/--
error: could not prove that 'div_mul_le'' is well defined assuming its conditions, unsolved obligations:
a b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations div_mul_le'` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] div_mul_le'

-- `#well_defined_obligations foo` only asks, without checking anything: when is `foo` well
-- defined? For a theorem these are the obligations that its hypotheses do not already give.
/--
info: div_mul_le' a b is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined_obligations div_mul_le'

/-- info: div_mul_le a b hb is always well defined -/
#guard_msgs in
#well_defined_obligations div_mul_le

-- The witness from section 1: the body of the `∃` would have to be meaningful for every `n`.
-- Nobody can prove that, so this statement cannot be certified as it stands.
/--
info: junk_witness is well defined if
  ∀ (n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations junk_witness

-- Only the statement is checked. A proof may divide by zero as much as it likes.
@[well_defined]
theorem proof_is_free (a : Nat) : a = a := by
  have : a / 0 = 0 := Nat.div_zero a
  rfl

/-! ## 4. What is known where: hypotheses and guards

The checker reads a statement from left to right. Each obligation has to follow from what is known
at that point: the hypotheses before it, and the *guards* around it. -/

section

variable (n : Nat)

-- The premise of an implication is known in its conclusion. The obligation `m ≠ 0` appears
-- together with its context, and is trivially true.
/-- info: ∀ (m : Nat), m ≠ 0 → m ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (∀ m : Nat, m ≠ 0 → 10 / m = 5)

-- `∧`: the right side may assume the left side ...
/-- info: n ≠ 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n ≠ 0 ∧ 10 / n = 5)

-- ... but not the other way round. Here the division comes first and nothing protects it.
/-- info: n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (10 / n = 5 ∧ n ≠ 0)

-- `∨`: the right side may assume that the left side is false.
/-- info: ¬n = 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (n = 0 ∨ 10 / n = 5)

-- `if`: each branch knows whether the condition holds.
/-- info: ¬n = 0 → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (if n = 0 then 0 else 10 / n)

-- `match`: each alternative knows which pattern matched.
/-- info: ∀ (m : Nat), n = m.succ → n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (match n with | 0 => 0 | m + 1 => 10 / n)

end

-- The hypotheses of a theorem are read in order too: `h` divides before `hb` is there.
theorem late_hypothesis (a b : Nat) (h : a / b = 1) (hb : b ≠ 0) : a ≠ 0 := by
  rintro rfl; simp at h

/--
info: late_hypothesis a b h hb is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined_obligations late_hypothesis

/-! ## 5. Definitions with conditions

A definition can be partial itself. `@[well_defined if c]` on a definition does two things:

1. it *registers* `c` as the condition of the definition, which every use has to establish;
2. it *checks* that the definition is well defined when `c` holds. -/

@[well_defined if b ≠ 0]
def safeDiv (a b : Nat) : Nat := a / b

/--
info: safeDiv a b is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined safeDiv

-- A use has to establish the condition. Here `0 < b` is enough: obligations are proven
-- automatically where that is easy (section 6).
@[well_defined]
theorem safeDiv_le (a b : Nat) (hb : 0 < b) : safeDiv a b ≤ a := Nat.div_le_self a b

/--
error: could not prove that 'safeDiv_zero' is well defined assuming its conditions, unsolved obligations:
a : Nat
⊢ 0 ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations safeDiv_zero` shows what is missing)
-/
#guard_msgs in
@[well_defined]
theorem safeDiv_zero (a : Nat) : safeDiv a 0 = 0 := Nat.div_zero a

-- Conditions that do not cover the definition are rejected. The junk is reported here, once, and
-- not again at every use: for its users, `uncovered a b` needs `a < 100` and nothing else.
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

-- Without `if`, the claim is "well defined for all arguments". It is checked in the same way.
@[well_defined]
def guardedDiv (a b : Nat) : Nat := if b = 0 then 0 else a / b

-- Several conditions go in a list. Each may use the ones before it: the second condition
-- subtracts, which is fine because of the first.
@[well_defined if [b ≤ a, a - b ≠ 0]]
def invGap (a b : Nat) : Nat := 100 / (a - b)

-- A recursive call is a use like any other: it has to establish the conditions again.
@[well_defined if b ≠ 0]
def sumDivs (n b : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k / b + sumDivs k b

-- A constant has no arguments that a condition could talk about. If it is junk, the check fails.
/--
error: could not prove that 'junkConstant' is well defined assuming its conditions, unsolved obligations:
⊢ 0 ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def junkConstant : Nat := 1 / 0

/-! ## 6. Proving obligations

Every obligation is first tried with `grind`. What it cannot prove is left to the tactic after
`by`, which sees the conditions of the tag as `h_wd` (several: `h_wd_1`, `h_wd_2`, …). -/

def Good (b : Nat) : Prop := b ≠ 0

-- `grind` does not unfold `Good`, so the check fails ...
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

-- ... until we prove the obligation ourselves.
@[well_defined if Good b by exact h_wd]
def goodDiv' (a b : Nat) : Nat := a / b

-- The same works on a theorem, and when tagging after the fact.
theorem goodDiv_le (a b : Nat) (h : Good b) : a / b ≤ a := Nat.div_le_self a b

attribute [well_defined by exact h] goodDiv_le

-- An obligation that is evidently true but hard may be closed with `sorry`. As always, Lean
-- warns, and `#print axioms` shows it.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
@[well_defined if Good b by sorry]
def sorryDiv (a b : Nat) : Nat := a / b

/-- info: 'sorryDiv.well_defined' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms sorryDiv.well_defined

/-! ## 7. Tagging functions of other libraries

The attribute is for declarations of the current file. Everything else gets its tag from
`declare_well_defined`, as `/` and `-` did in section 2. Such a tag is checked like the attribute:
against the definition of the function. -/

-- `Nat.lcm m n` is defined as `m * n / Nat.gcd m n`. Claiming that it is always meaningful
-- fails, because the check finds the division in its definition. (`local`, so that the wrong
-- claim is gone after the section.)
section

/--
error: could not prove that the pattern
  fun m n ↦ m.lcm n
is well defined assuming its conditions, unsolved obligations:
m n : Nat
⊢ m.gcd n ≠ 0
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
local declare_well_defined (m n : Nat) : Nat.lcm m n if []

end

-- With a condition that excludes `0 / 0`, the tag is accepted: `grind` proves `m.gcd n ≠ 0` from
-- it. (Whether `lcm 0 0 = 0` is junk is debatable. The check made us decide.)
declare_well_defined (m n : Nat) : Nat.lcm m n if m ≠ 0 ∨ n ≠ 0

-- Notation needs no tag of its own if the function behind it has one: `7 % 2` is `Nat.mod 7 2`.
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

-- A tag can be generic. This one covers division in every field at once. There is no definition
-- to check it against (the field is a variable), so it has to be marked `trusted`: the condition
-- is taken on faith. A linter reports every trusted tag, to keep them few and reviewed.
-- (`Lean.Grind.Field` is the class of fields in core. With Mathlib it would be `DivisionRing`.)
/--
warning: the conditions of the pattern
  fun {α} [Lean.Grind.Field α] a b ↦ a / b
are trusted: they are not checked to make it well defined

Note: This linter can be disabled with `set_option linter.wellDefined.trusted false`
-/
#guard_msgs in
declare_well_defined trusted {α : Type} [Lean.Grind.Field α] (a b : α) : a / b if b ≠ 0

section

variable (q : Rat)

/-- info: q - 1 ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (1 / (q - 1))

end

/-! ## 8. Functions as arguments

A function that is passed on, instead of applied, could be called anywhere. So it has to be well
defined everywhere, unless the receiver says where it needs it. -/

@[well_defined if n ≠ 0]
def inv (n : Nat) : Nat := 100 / n

section

variable (l : List Nat)

-- `List.map` has no tag yet: `inv` is needed at every `n`, which is hopeless.
/-- info: ∀ (n : Nat), n ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (l.map inv)

end

-- The tag of the receiver says where it calls its argument, with `DefinedAt (f x)`. This is
-- checked against the definition of `List.map`, which indeed applies `f` only to elements of `l`.
declare_well_defined {α β : Type} (f : α → β) (l : List α) :
  l.map f if ∀ x ∈ l, DefinedAt (f x)

section

variable (l : List Nat)

-- At a use, `DefinedAt (f x)` is replaced by the conditions of the function that is passed.
/-- info: ∀ (x : Nat), x ∈ l → x ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (l.map inv)

-- A function without conditions leaves nothing to prove.
/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (l.map fun x => x + 1)

end

-- So this statement can be certified: no element of the list is `0`.
@[well_defined]
theorem map_inv : [1, 2, 5].map inv = [100, 50, 20] := rfl

-- The same in your own definitions: the condition says where the parameter `f` is needed, and
-- the check makes sure that the definition applies `f` nowhere else.
@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def sumBelow (f : Nat → Nat) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => f k + sumBelow f k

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

/-! ## 9. What a passing check does not say

A certificate says: *assuming the tags*, every tagged term is used inside its stated domain. It is
only as good as the tags. Three things to keep in mind. -/

/-! ### A definition without a tag counts as always well defined -/

def junky (x : Nat) : Nat := 10 / x

-- Nothing is known about `junky`, so nothing is asked, and the check passes. A linter says what
-- the check passed over.
/--
warning: 'uses_junky' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  junky
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
theorem uses_junky : junky 0 = 0 := rfl

-- A second linter reports `junky` itself: a definition that uses tagged terms and has no tag.
-- It runs at the end of the file; `lintUntaggedNow` runs it here. A definition that uses no
-- terms with conditions (`double`) needs no tag, and the linter is silent about it.
def double (x : Nat) : Nat := 2 * x

/--
warning: 'junky' has no `well_defined` tag, but its definition uses terms that have conditions:
  10 / x
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
-/
#guard_msgs in
run_cmd lintUntaggedNow

-- The fix is a tag. From now on a use of `junky` has to establish `x ≠ 0`, so `uses_junky` would
-- no longer pass.
attribute [well_defined if x ≠ 0] junky

/--
info: uses_junky is well defined if
  0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations uses_junky

/-! ### A tag at the bottom is a claim

The tags of `/` and `-` in section 2 passed their check, but there was nothing to check them
against: `Nat.div` and `Nat.sub` have no tags below them. That `a / b` needs `b ≠ 0` is a
mathematical judgement which a human makes and reviews. A check makes everything built on top
consistent with these claims. It cannot tell whether they are the right ones. -/

/-! ### Some switches trust instead of checking

`declare_well_defined trusted` (section 7) and `set_option well_defined.checkValues false`
register conditions without checking that they suffice. Each has a linter that reports its use,
and so has a tag that takes conditions away from a more general one (`linter.wellDefined.override`).
-/

/-! ## 10. Summary

| Syntax | What it does |
|---|---|
| `declare_well_defined (xs) : t if c` | tags the term `t` with the condition `c`, and checks it |
| `declare_well_defined trusted …` | the same without the check |
| `@[well_defined if c] def f …` | registers `c` for the uses of `f`, checks `f` assuming `c` |
| `@[well_defined if [c₁, c₂]]` | several conditions, each assuming the earlier ones |
| `@[well_defined] def f …` | `f` is well defined for all arguments |
| `@[well_defined] theorem foo …` | checks the statement of `foo` |
| `@[well_defined … by tac]` | proves with `tac` what `grind` leaves open, using `h_wd` |
| `attribute [well_defined …] foo` | tags a declaration of the current file after the fact |
| `DefinedAt (f x)` in a condition | where a function argument `f` is needed |
| `foo.well_defined` | the certificate of a passed check |
| `#well_defined_obligations foo` | when `foo` is well defined; checks nothing |
| `#well_defined f` | the registered conditions of `f` |
| `#well_defined_at e` | the conditions of the term `e`, and the tag they come from |
| `well_defined% e` | the proposition that `e` is well defined |

Where to go from here: `WellDefinedTest/` has a test for every feature and every fixed bug,
`doc/well_defined.pdf` describes the semantics by edge case, `WellDefinedMathlib/` holds the tags
for core and Mathlib, and `benchmark/` applies all of this to miniF2F, LeanTriathlon and
formal-conjectures.
-/
