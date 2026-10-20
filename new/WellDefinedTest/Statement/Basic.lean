import WellDefined

/-! Tests for the checks of `@[well_defined]` that only need core Lean. -/

set_option linter.unusedVariables false

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

/-! ## Hypotheses and conclusion -/

theorem t1 (a b : Nat) (h : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b

attribute [well_defined] t1

/-- info: t1.well_defined (b : Nat) (h : b ≠ 0) : b ≠ 0 -/
#guard_msgs in
#check t1.well_defined

theorem t2 (a b : Nat) : a / b * b ≤ a := Nat.div_mul_le_self a b

/--
error: could not prove that 't2' is well defined assuming its conditions, unsolved obligations:
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations t2` lists all obligations)
-/
#guard_msgs in
attribute [well_defined] t2

/--
info: well-definedness obligations of 't2':
  ✗ ∀ (b : Nat), b ≠ 0
-/
#guard_msgs in
#well_defined_obligations t2

-- Each hypothesis may only use the previous ones.
theorem t3 (a b : Nat) (h : a / b = 1) (hb : b ≠ 0) : True := trivial

/--
error: could not prove that 't3' is well defined assuming its conditions, unsolved obligations:
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations t3` lists all obligations)
-/
#guard_msgs in
attribute [well_defined] t3

theorem t4 (a b : Nat) (hb : b ≠ 0) (h : a / b = 1) : True := trivial

attribute [well_defined] t4

/-! ## Short-circuiting `∧`, `∨`, `if` -/

theorem t5 (a b : Nat) : b ≠ 0 ∧ a / b = 1 → True := fun _ => trivial

attribute [well_defined] t5

theorem t6 : ∀ a b : Nat, b = 0 ∨ a / b ≤ a := fun _ _ => .inr (Nat.div_le_self _ _)

attribute [well_defined] t6

-- The order matters: the right disjunct may assume the negation of the left one, not vice versa.
theorem t6' : ∀ a b : Nat, a / b ≤ a ∨ b = 0 := fun _ _ => .inl (Nat.div_le_self _ _)

/--
error: could not prove that 't6'' is well defined assuming its conditions, unsolved obligations:
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations t6'` lists all obligations)
-/
#guard_msgs in
attribute [well_defined] t6'

/-! ## Bodies of definitions

`@[well_defined]` also checks the value of a definition, assuming the definition's conditions
(uses have to establish them before the value is reached). -/

def f1 (a b : Nat) : Nat := if b = 0 then 0 else a / b

/--
info: well-definedness obligations of 'f1':
  ✓ ∀ (b : Nat), ¬b = 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations f1

attribute [well_defined] f1

def f2 (a b : Nat) : Nat := if h : b = 0 then 0 else a / b

/--
info: well-definedness obligations of 'f2':
  ✓ ∀ (b : Nat), ¬b = 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations f2

-- An untagged definition is used on all inputs, so its body must be well defined on all of them.
def f3 (a b : Nat) : Nat := a / b

/--
info: well-definedness obligations of 'f3':
  ✗ ∀ (b : Nat), b ≠ 0
-/
#guard_msgs in
#well_defined_obligations f3

/--
error: could not prove that 'f3' is well defined assuming its conditions, unsolved obligations:
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations f3` lists all obligations)
-/
#guard_msgs in
attribute [well_defined] f3

-- Conditions covering the body.
@[well_defined if [b ≠ 0]]
def f4 (a b : Nat) : Nat := a / b

-- Uses of `f4` must respect its conditions.
theorem t7 (a : Nat) : f4 a 2 ≤ a := Nat.div_le_self _ _

attribute [well_defined] t7

/-! ## Recursive definitions: recursive calls are checked against the own conditions -/

@[well_defined if [b ≠ 0]]
def g (n b : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => k / b + g k b

-- Identical obligations (here from `k / b` and `g k b`) are only listed once, and hypotheses
-- unrelated to an obligation (here `n = k.succ`) are dropped. The value may assume `b ≠ 0`.
/--
info: well-definedness obligations of 'g':
  ✓ ∀ (b : Nat), b ≠ 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations g

-- The recursive call `bad k` needs `0 < k`, which does not follow from `0 < n`.
/--
error: could not prove that 'bad' is well defined assuming its conditions, unsolved obligations:
n : Nat
h_wd : 0 < n
k : Nat
h : n = k.succ
⊢ 0 < k
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations bad` lists all obligations)
-/
#guard_msgs in
@[well_defined if [0 < n]]
def bad (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => bad k

/--
info: well-definedness obligations of 'bad':
  ✗ ∀ (n : Nat), 0 < n → ∀ (k : Nat), n = k.succ → 0 < k
-/
#guard_msgs in
#well_defined_obligations bad

/-! ## Binders and nested conditions -/

theorem t8 : ∃ n : Nat, 10 / (n + 1) = 5 := ⟨1, rfl⟩

attribute [well_defined] t8

theorem t9 (a b c : Nat) (hc : c ≠ 0) (h : b / c ≠ 0) : a / (b / c) ≤ a := Nat.div_le_self _ _

attribute [well_defined] t9

/--
info: well-definedness obligations of 't9':
  ✓ ∀ (c : Nat), c ≠ 0 → c ≠ 0
  ✓ ∀ (b c : Nat), c ≠ 0 → b / c ≠ 0 → c ≠ 0
  ✓ ∀ (b c : Nat), c ≠ 0 → b / c ≠ 0 → b / c ≠ 0
-/
#guard_msgs in
#well_defined_obligations t9

/-! ## Manual proofs of the remaining obligations -/

def Good (b : Nat) : Prop := b ≠ 0

theorem t10 (a b : Nat) (h : Good b) : a / b ≤ a := Nat.div_le_self _ _

/--
error: could not prove that 't10' is well defined assuming its conditions, unsolved obligations:
b : Nat
h : Good b
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations t10` lists all obligations)
-/
#guard_msgs in
attribute [well_defined] t10

attribute [well_defined by exact h] t10

theorem t11 (a b : Nat) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

/-- warning: all obligations were discharged automatically, the tactic is unused -/
#guard_msgs in
attribute [well_defined by exact h] t11

/--
error: cannot generate the certificate 't11.well_defined': a declaration with this name already exists (is 't11' already tagged `@[well_defined]`?)
-/
#guard_msgs in
attribute [well_defined] t11

/-! ## No obligations -/

theorem t12 : 1 + 1 = 2 := rfl

attribute [well_defined] t12

/-- info: t12.well_defined : True -/
#guard_msgs in
#check t12.well_defined

/-- info: 't12' has no well-definedness obligations -/
#guard_msgs in
#well_defined_obligations t12

/-! ## Switching the discharger off -/

theorem t13 (a b c : Nat) (hb : b ≠ 0) (hc : c ≤ a) : a / b + (a - c) ≤ 2 * a := by
  have := Nat.div_le_self a b; omega

-- Without the discharger, every obligation must be proven by hand ...
/--
error: could not prove that 't13' is well defined assuming its conditions, unsolved obligations:
b : Nat
hb : b ≠ 0
⊢ b ≠ 0

a c : Nat
hc : c ≤ a
⊢ c ≤ a
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations t13` lists all obligations)
-/
#guard_msgs in
set_option well_defined.autoDischarge false in
attribute [well_defined] t13

/--
info: well-definedness obligations of 't13':
  · ∀ (b : Nat), b ≠ 0 → b ≠ 0
  · ∀ (a c : Nat), c ≤ a → c ≤ a
-/
#guard_msgs in
set_option well_defined.autoDischarge false in
#well_defined_obligations t13

-- ... in the order listed by `#well_defined_obligations`.
set_option well_defined.autoDischarge false in
attribute [well_defined by
  · exact hb
  · exact hc] t13

/-- info: t13.well_defined : (∀ (b : Nat), b ≠ 0 → b ≠ 0) ∧ ∀ (a c : Nat), c ≤ a → c ≤ a -/
#guard_msgs in
#check t13.well_defined

-- The option can also be set for a whole section; outside it the discharger is used again.
section Manual
set_option well_defined.autoDischarge false

theorem t14 (a b : Nat) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

attribute [well_defined by exact h] t14

end Manual

theorem t15 (a b : Nat) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

attribute [well_defined] t15
