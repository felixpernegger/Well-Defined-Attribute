module

public import WellDefined

/-! Tests for `∃ x, p x` tagged as the core mirror tags it: well defined if `p` is well defined
everywhere, or is well defined and holds at some `x`. Without the tag, `∃` is a binder like `∀`
(see `Statement/Basic.lean`). Also: a condition whose `DefinedAt`s are met is no obligation and no
use of a term with conditions. -/

@[expose] public section

set_option linter.unusedVariables false

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

-- `Exists` is an inductive type: there is no value to check the conditions against.
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Sort _} (p : α → Prop) :
    Exists p if [(∀ x, DefinedAt (p x)) ∨ ∃ x, DefinedAt (p x) ∧ p x]

/-! ## The condition: well defined everywhere, or at a witness -/

/-- info: (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 5 : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, 10 / m = 5)

-- The same condition under a negation: a false `∃` needs a body that is well defined everywhere
-- (this one is false only because `10 / 0 = 0`).
/-- info: (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 11 : Prop -/
#guard_msgs in
#check well_defined% (¬∃ m : Nat, 10 / m = 11)

-- A guard on the wrong side does not make the body well defined everywhere, but a witness does.
/-- info: (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 5 ∧ x ≠ 0 : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, 10 / m = 5 ∧ m ≠ 0)

-- A guard that does not give the condition directly stays (and `grind` proves the left side).
/--
info: (∀ (x : Nat), x > 0 → x ≠ 0) ∨ ∃ x, (x > 0 → x ≠ 0) ∧ x > 0 ∧ 10 / x = 5 : Prop
-/
#guard_msgs in
#check well_defined% (∃ m > 0, 10 / m = 5)

/--
info: (∀ (x : Nat), (∀ (x : Nat), x ≠ 0) ∨ ∃ x_1, x_1 ≠ 0 ∧ x / x_1 = 5) ∨
  ∃ x, ((∀ (x : Nat), x ≠ 0) ∨ ∃ x_1, x_1 ≠ 0 ∧ x / x_1 = 5) ∧ ∃ n, x / n = 5 : Prop
-/
#guard_msgs in
#check well_defined% (∃ m n : Nat, m / n = 5)

/-- info: ∀ (k : Nat), (∀ (x : Nat), k ≠ 0) ∨ ∃ x, k ≠ 0 ∧ x / k = 5 : Prop -/
#guard_msgs in
#check well_defined% (∀ k : Nat, ∃ m : Nat, m / k = 5)

/-! ## A body that is well defined everywhere: no obligation -/

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, m * m = 5)

-- The conditions of the body that follow directly from its guards, or from the hypotheses around
-- the `∃`, are met.
/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, m ≠ 0 ∧ 10 / m = 5)

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (∃ m : Nat, ∃ h : m ≠ 0, 10 / m = 5)

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (∀ k : Nat, k ≠ 0 → ∃ m : Nat, m / k = 5)

/-! ## Predicates that are not a `fun` -/

set_option linter.wellDefined.untagged false in
/-- A predicate without conditions. -/
def IsSq (n : Nat) : Prop := ∃ m, m * m = n

/-- A predicate with a condition. -/
@[well_defined if n ≠ 0] def Half (n : Nat) : Prop := 10 / n = 5

/-- info: True : Prop -/
#guard_msgs in
#check well_defined% (Exists IsSq)

/-- info: (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ Half x : Prop -/
#guard_msgs in
#check well_defined% (Exists Half)

/-! ## Theorems -/

theorem e1 : ∃ n : Nat, 10 / n = 5 := ⟨2, rfl⟩

/--
info: e1 is well defined if
  (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 5
-/
#guard_msgs in
#well_defined_obligations e1

-- Certified by a witness at which the body is well defined.
attribute [well_defined by exact .inr ⟨2, by decide, rfl⟩] e1

/-- info: e1.well_defined : (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 5 -/
#guard_msgs in
#check e1.well_defined

-- A false `∃` with a body that is well defined everywhere.
theorem e2 : ¬∃ n : Nat, n * n = 2 := by
  intro ⟨n, h⟩
  have : n < 2 := Nat.lt_of_not_le fun h2 => by
    have := Nat.mul_le_mul h2 h2
    omega
  match n, this with
  | 0, _ => simp at h
  | 1, _ => simp at h

attribute [well_defined] e2

-- A hypothesis is checked like the conclusion: before it is assumed.
theorem e3 (h : ∃ n : Nat, 10 / n = 5) : True := trivial

/--
info: e3 h is well defined if
  (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ 10 / x = 5
-/
#guard_msgs in
#well_defined_obligations e3

theorem e4 (n : Nat) (hn : n ≠ 0) : ∃ m : Nat, m / n = 0 := ⟨0, Nat.zero_div n⟩

attribute [well_defined] e4

/-- info: e4 n hn is always well defined -/
#guard_msgs in
#well_defined_obligations e4

/-! ## Definitions -/

-- The condition of the definition makes the body well defined everywhere.
/-- A definition with a condition. -/
@[well_defined if n ≠ 0] def Mult (n : Nat) : Prop := ∃ m, m / n = 2

/--
error: could not prove that 'Junk' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ (∀ (x : Nat), x ≠ 0) ∨ ∃ x, x ≠ 0 ∧ n / x = 2
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
/-- A definition whose body is well defined at a witness only for some `n`. -/
@[well_defined] def Junk (n : Nat) : Prop := ∃ m, n / m = 2

/-! ## An `∃` behind an instance: `c ∣ a` is `∃ x, a = c * x`

The condition of the `∃` is not checked again (it is well defined by construction), and the
conditions of its body that are obligations already are met. -/

/-- Exact division. -/
opaque quo (a b : Nat) : Nat

set_option linter.wellDefined.trusted false in
declare_well_defined trusted (a b : Nat) : quo a b if [b ∣ a]

section

variable (a b c d : Nat)

/-- info: b ∣ a ∧ c ∣ quo a b ∧ d ∣ quo (quo a b) c : Prop -/
#guard_msgs in
#check well_defined% (quo (quo (quo a b) c) d)

-- The arguments of `∣` are checked first, so the `∃` it unfolds to asks nothing more.
/-- info: b ∣ a : Prop -/
#guard_msgs in
#check well_defined% (c ∣ quo a b)

end

/-! ## The linter `linter.wellDefined.untagged`

A term whose conditions only ask that its function arguments are well defined, and are met, is no
use of a term with conditions: a definition needs no tag for it. The linter checks at the end of
the file; here the check is run early (`lintUntaggedNow`). -/

/-- An operation that only needs its function on a list. -/
opaque opSum (f : Nat → Nat) (l : List Nat) : Nat

set_option linter.wellDefined.trusted false in
declare_well_defined trusted (f : Nat → Nat) (l : List Nat) :
    opSum f l if [∀ x, x ∈ l → DefinedAt (f x)]

-- Not flagged: an `∃` whose body is well defined everywhere, a delegation that is met.
/-- An `∃` whose body is well defined everywhere. -/
def u1 (n : Nat) : Prop := ∃ m, m * m = n
/-- A delegation that is met. -/
def u4 (l : List Nat) : Nat := opSum (fun x => x + 1) l

-- The body is flagged, the `∃` is not.
/-- An `∃` with a guarded body. -/
def u2 (n : Nat) : Prop := ∃ m, m ≠ 0 ∧ n / m = 2

-- Each term is listed once, although the condition of `∃` mentions the body twice.
/-- An `∃` whose body has a condition. -/
def u3 (n : Nat) : Prop := ∃ m, n / m = 2

/-- A delegation that is not met. -/
def u5 (l : List Nat) : Nat := opSum (fun x => 10 / x) l

/--
warning: 'u2' has no `well_defined` tag, but its definition uses terms that have conditions:
  n / x
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'u3' has no `well_defined` tag, but its definition uses terms that have conditions:
  ∃ m, n / m = 2
  n / x
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'u5' has no `well_defined` tag, but its definition uses terms that have conditions:
  opSum (fun x ↦ 10 / x) l
  10 / x
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
-/
#guard_msgs in
run_cmd lintUntaggedNow

set_option linter.wellDefined.untagged false
