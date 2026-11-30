module

public import WellDefined

/-! Tests for how the conditions of a declaration are specified with `@[well_defined if …]` and
tied to its value: the tag defines the conditions and checks that they make the declaration well
defined (its parameters' types, its type, the conditions themselves, its value), for definitions,
statement-like definitions `def foo : Prop := …` and theorems. -/

@[expose] public section

set_option linter.unusedVariables false
-- Untagged definitions are tested on purpose (the linter has its own tests in `Linter.lean`).
set_option linter.wellDefined.untagged false
-- Patterns of these tests are not always proven (the check has its own tests).
set_option linter.wellDefined.trusted false

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

/-! ## The conditions cover the value -/

-- The value may assume the conditions (`b ≤ a` for `a - b`, `b ≠ 0` for `/ b`).
@[well_defined if [b ≠ 0, b ≤ a]]
def subDiv (a b : Nat) : Nat := (a - b) / b

/--
info: subDiv a b is well defined if
  b ≠ 0
  b ≤ a
-/
#guard_msgs in
#well_defined subDiv

-- The certificate states what was checked.
/--
info: subDiv.well_defined : (∀ (a b : Nat), b ≠ 0 → b ≤ a → b ≤ a) ∧ ∀ (a b : Nat), b ≠ 0 → b ≤ a → b ≠ 0
-/
#guard_msgs in
#check subDiv.well_defined

-- Uses have to establish them.
@[well_defined]
theorem useSubDiv (a b : Nat) (hb : b ≠ 0) (h : b ≤ a) : subDiv a b ≤ a := by
  unfold subDiv; have := Nat.div_le_self (a - b) b; omega

/--
error: could not prove that 'useSubDivBad' is well defined assuming its conditions, unsolved obligations:
a b : Nat
hb : b ≠ 0
⊢ b ≤ a
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations useSubDivBad` shows what is missing)
-/
#guard_msgs in
@[well_defined]
theorem useSubDivBad (a b : Nat) (hb : b ≠ 0) : subDiv a b ≤ a := by
  unfold subDiv; have := Nat.div_le_self (a - b) b; omega

-- The conditions only have to be sufficient: they may be stricter than the value needs.
@[well_defined if [b ≠ 0, a < 100]]
def smallDiv (a b : Nat) : Nat := a / b

@[well_defined if a < 100]
def noNeed (a b : Nat) : Nat := a + b

/-! ## Conditions that do not cover the value are rejected -/

/--
error: could not prove that 'uncovered' is well defined assuming its conditions, unsolved obligations:
a : Nat
h_wd : a < 100
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if [a < 100]]
def uncovered (a b : Nat) : Nat := a / b

-- The conditions stay registered (they are what the tag says), so uses are not affected by the
-- failure.
/--
info: uncovered a b is well defined if
  a < 100
-/
#guard_msgs in
#well_defined uncovered

run_meta if (← getEnv).contains `uncovered.well_defined then throwError "certificate"

/--
info: uncovered a b is well defined if
  a < 100
-/
#guard_msgs in
#well_defined_obligations uncovered

/-! ## No conditions: always well defined, which is checked -/

@[well_defined]
def safeDiv (a b : Nat) : Nat := a / (b + 1)

/-- info: safeDiv a b is always well defined -/
#guard_msgs in
#well_defined safeDiv

run_meta unless ← isMarkedAlwaysWellDefined ``safeDiv do throwError "safeDiv"

@[well_defined]
theorem useSafeDiv (a b : Nat) : safeDiv a b ≤ a := Nat.div_le_self _ _

/--
info: useSafeDiv a b is always well defined
-/
#guard_msgs in
#well_defined_obligations useSafeDiv

/-! ## Manual proofs: `by` -/

def Good (b : Nat) : Prop := b ≠ 0

@[well_defined if Good b by exact h_wd]
def goodDiv (a b : Nat) : Nat := a / b

-- With several obligations, the tactic runs on all remaining goals.
set_option well_defined.autoDischarge false in
@[well_defined if [b ≠ 0, b ≤ a] by
  · exact h_wd_2
  · exact h_wd_1]
def subDiv' (a b : Nat) : Nat := (a - b) / b

/-- warning: all obligations were discharged automatically, the tactic is unused -/
#guard_msgs in
@[well_defined if b ≠ 0 by simp]
def okDiv (a b : Nat) : Nat := a / b

/-- warning: 'plain' has no well-definedness obligations, the tactic is unused -/
#guard_msgs in
@[well_defined by simp]
def plain (a : Nat) : Nat := a + 1

-- A `sorry` shows up in the certificate.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
@[well_defined if Good b by sorry]
def sorryDiv (a b : Nat) : Nat := a / b

/-- info: 'sorryDiv.well_defined' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms sorryDiv.well_defined

/-! ## Statements: definitions of type `Prop`

The statement is the value, which is checked. -/

@[well_defined]
def Stmt : Prop := ∀ n : Nat, 10 / (n + 1) ≤ 10

/--
error: could not prove that 'BadStmt' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def BadStmt : Prop := ∀ n : Nat, 10 / n ≤ 10

/-! ## Theorems: the statement is checked, not the proof -/

@[well_defined]
theorem proofOk (a : Nat) : a / 1 = a := Nat.div_one a

@[well_defined]
theorem proofJunk (a : Nat) : a + 0 = a := by have := a / 0; rfl

/-- error: a theorem has no well-definedness conditions; `@[well_defined]` checks that its statement is well defined -/
#guard_msgs in
@[well_defined if a ≠ 0]
theorem thmCond (a : Nat) (h : a ≠ 0) : a / a = 1 := Nat.div_self (Nat.pos_of_ne_zero h)

/-! ## The type is checked, assuming the conditions from the parameters they mention on -/

/--
error: could not prove that 'vec' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def vec (n : Nat) : Fin (10 / n) → Nat := fun _ => 0

-- The type is only reached through uses, which establish the conditions: it may rely on them, ...
@[well_defined if n ≠ 0]
def typeCond (n : Nat) : Fin (10 / n + 1) := 0

/-- info: typeCond.well_defined (n : Nat) (h_wd : n ≠ 0) : n ≠ 0 -/
#guard_msgs in
#check typeCond.well_defined

-- ... and on the earlier hypotheses.
@[well_defined]
def typeOk (n : Nat) (h : n ≠ 0) : Fin (10 / n + 1) := 0

-- The same holds for the types of the parameters after those that the condition mentions.
@[well_defined if n ≠ 0]
def paramCond (n : Nat) (x : Fin (10 / n + 1)) (_h : 10 / n = 1) : Nat := x

/--
error: could not prove that 'paramJunk' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0

n : Nat
x : Fin (10 / n + 1)
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def paramJunk (n : Nat) (x : Fin (10 / n + 1)) : Nat := x

-- A condition is not assumed before all the parameters it mentions: here `m` comes after `x`.
/--
error: could not prove that 'paramLate' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if n ≠ 0 ∧ m ≠ 0]
def paramLate (n : Nat) (x : Fin (10 / n + 1)) (m : Nat) : Nat := x / m

-- Stated on its own, the condition on `n` is assumed in time.
@[well_defined if [n ≠ 0, m ≠ 0]]
def paramSplit (n : Nat) (x : Fin (10 / n + 1)) (m : Nat) : Nat := x / m

/--
info: paramSplit.well_defined :
  (∀ (n : Nat), n ≠ 0 → n ≠ 0) ∧
    (∀ (n : Nat), n ≠ 0 → ∀ (x : Fin (10 / n + 1)) (m : Nat), m ≠ 0 → n ≠ 0) ∧
      ∀ (n : Nat), n ≠ 0 → ∀ (x : Fin (10 / n + 1)) (m : Nat), m ≠ 0 → m ≠ 0
-/
#guard_msgs in
#check paramSplit.well_defined

-- The conditions keep their order (each may rely on the previous ones): one behind a condition
-- on a later parameter comes late as well.
/--
error: could not prove that 'paramOrder' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if [m ≠ 0, n ≠ 0]]
def paramOrder (n : Nat) (x : Fin (10 / n + 1)) (m : Nat) : Nat := x / m

/-! ## Not checking the value: `well_defined.checkValues` and its linter -/

-- The conditions are trusted to cover the value; the linter warns about this.
/--
warning: 'trusted' is tagged `@[well_defined]` without checking that its conditions make its value well defined (`well_defined.checkValues` is `false`)

Note: This linter can be disabled with `set_option linter.wellDefined.uncheckedValue false`
-/
#guard_msgs in
set_option well_defined.checkValues false in
@[well_defined]
def trusted (a b : Nat) : Nat := a / b

/-- info: trusted a b is always well defined -/
#guard_msgs in
#well_defined trusted

-- The type and the conditions are still checked.
/--
error: could not prove that 'trustedType' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
set_option well_defined.checkValues false in
set_option linter.wellDefined.uncheckedValue false in
@[well_defined]
def trustedType (n : Nat) : Fin (10 / n + 1) := 0

-- Silencing the linter.
#guard_msgs in
set_option well_defined.checkValues false in
set_option linter.wellDefined.uncheckedValue false in
@[well_defined]
def trusted' (a b : Nat) : Nat := a / b

-- Theorems have no value to check, so the linter does not apply.
#guard_msgs in
set_option well_defined.checkValues false in
@[well_defined]
theorem trustedThm (a : Nat) : a / 1 = a := Nat.div_one a

/-! ## `declare_well_defined trusted` is not checked -/

def extDiv (a b : Nat) : Nat := a / b

declare_well_defined trusted (x y : Nat) : extDiv x y if [x < 10]

/--
info: extDiv 3 4 is well defined if
  3 < 10
by the pattern
  fun x y ↦ extDiv x y
-/
#guard_msgs in
#well_defined_at extDiv 3 4

/-! ## Errors -/

/-- error: Unknown identifier `c` -/
#guard_msgs in
@[well_defined if c ≠ 0]
def badCond (a b : Nat) : Nat := a / b

/--
error: cannot generate the certificate 'okDiv.well_defined': a declaration with this name already exists (is 'okDiv' already tagged `@[well_defined]`?)
-/
#guard_msgs in
attribute [well_defined if b ≠ 0] okDiv

-- A variable named `body` (formerly a keyword of the attribute).
@[well_defined if [body, b ≠ 0]]
def bodyVar (body : Prop) (a b : Nat) : Nat := a / b

-- Declarations without a value.
@[well_defined if n ≠ 0]
opaque opq (n : Nat) : Nat
