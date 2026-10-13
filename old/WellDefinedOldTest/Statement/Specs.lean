import WellDefinedOld

/-! Tests for how the conditions of a definition are specified and tied to its body:
`@[well_defined for body if …]`, `declare_well_defined … for body if …`, `well_defined_iff` for
all kinds of conditions, statement-like definitions `def foo : Prop := …`, and what
`prove_well_defined` checks for definitions. -/

set_option linter.unusedVariables false

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

/-! ## `for body if`: explicit conditions and the obligations of the body -/

@[well_defined for body if [b ≠ 0, b ≤ a]]
def subDiv (a b : Nat) : Nat := (a - b) / b

-- The obligations of the body may assume the explicit conditions (here they follow from them:
-- `b ≤ a` for `a - b`, `b ≠ 0` for `/ b`).
/--
info: subDiv a b is well defined if
  b ≠ 0
  b ≤ a
  subDiv.WellDefinedAt a b
where subDiv.WellDefinedAt a b unfolds to
  (b ≠ 0 → b ≤ a → b ≤ a) ∧ (b ≠ 0 → b ≤ a → b ≠ 0)
-/
#guard_msgs in
#well_defined subDiv

-- `well_defined_iff` proves that the explicit conditions cover the body.
well_defined_iff (a b : Nat) : subDiv a b if [b ≠ 0, b ≤ a]

/--
info: subDiv a b is well defined if
  b ≠ 0
  b ≤ a
simplified by 'subDiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined subDiv

-- Uses have to establish them.
theorem useSubDiv (a b : Nat) (hb : b ≠ 0) (h : b ≤ a) : subDiv a b ≤ a := by
  unfold subDiv; have := Nat.div_le_self (a - b) b; omega

prove_well_defined useSubDiv

-- The explicit conditions may be stricter than the body.
@[well_defined for body if [b ≠ 0, a < 100]]
def smallDiv (a b : Nat) : Nat := a / b

well_defined_iff (a b : Nat) : smallDiv a b if [b ≠ 0, a < 100]

/--
info: smallDiv a b is well defined if
  b ≠ 0
  a < 100
simplified by 'smallDiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined smallDiv

-- If they do not cover the body, the equivalence cannot be proven, and the obligations of the
-- body stay visible.
@[well_defined for body if [a < 100]]
def uncovered (a b : Nat) : Nat := a / b

/--
error: could not prove the equivalence automatically
  ∀ (a b : Nat), a < 100 ∧ uncovered.WellDefinedAt a b ↔ a < 100
provide a proof with `well_defined_iff … if … := proof`
-/
#guard_msgs in
well_defined_iff (a b : Nat) : uncovered a b if [a < 100]

/--
info: uncovered a b is well defined if
  a < 100
  uncovered.WellDefinedAt a b
where uncovered.WellDefinedAt a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined uncovered

-- A failed explicit proof does not register the simplification either.
/--
error: unsolved goals
a b : Nat
⊢ a < 100 ∧ uncovered.WellDefinedAt a b ↔ a < 100 ∧ b ≠ 0
-/
#guard_msgs in
well_defined_iff (a b : Nat) : uncovered a b if [a < 100, b ≠ 0] := by
  intro a b

/--
info: uncovered a b is well defined if
  a < 100
  uncovered.WellDefinedAt a b
where uncovered.WellDefinedAt a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined uncovered

/-! ## `for body` with `well_defined_iff … if []`: proven to be well defined on all inputs -/

-- (Without the discharger, the obligation `b + 1 ≠ 0` is kept in the predicate.)
set_option well_defined.autoDischarge false in
@[well_defined for body]
def safeDiv (a b : Nat) : Nat := a / (b + 1)

/--
info: safeDiv a b is well defined if
  safeDiv.WellDefinedAt a b
where safeDiv.WellDefinedAt a b unfolds to
  b + 1 ≠ 0
-/
#guard_msgs in
#well_defined safeDiv

run_meta if ← isMarkedAlwaysWellDefined ``safeDiv then throwError "safeDiv"

well_defined_iff (a b : Nat) : safeDiv a b if []

/--
info: safeDiv a b is always well defined
simplified by 'safeDiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined safeDiv

run_meta unless ← isMarkedAlwaysWellDefined ``safeDiv do throwError "safeDiv"

theorem useSafeDiv (a b : Nat) : safeDiv a b ≤ a := Nat.div_le_self _ _

/-- info: 'useSafeDiv' has no well-definedness obligations -/
#guard_msgs in
#well_defined_obligations useSafeDiv

-- A `for body` definition whose body has no obligations has no conditions; `if []` then has
-- nothing to prove and succeeds, so that `for body` + `well_defined_iff … if []` works uniformly.
@[well_defined for body]
def plain (a : Nat) : Nat := a + 1

#guard_msgs in
well_defined_iff (a : Nat) : plain a if []

/-- info: plain a is always well defined -/
#guard_msgs in
#well_defined plain

/-- warning: plain a has no well-definedness conditions, so there is nothing to prove; the proof is unused -/
#guard_msgs in
well_defined_iff (a : Nat) : plain a if [] := by simp

-- Other conditions cannot replace no conditions.
/-- error: plain a has no well-definedness conditions, which cannot be replaced by other ones -/
#guard_msgs in
well_defined_iff (a : Nat) : plain a if a ≠ 0

/-! ## Statements: definitions of type `Prop`

The statement is the value. For a `for body` statement, the value is covered by its conditions
(the obligations of its parameters' types, type and value), so `prove_well_defined` only checks its
type; `well_defined_iff … if []` proves that the statement is well defined. -/

set_option well_defined.autoDischarge false in
@[well_defined for body]
def Stmt : Prop := ∀ n : Nat, 10 / (n + 1) ≤ 10

/--
info: 'Stmt' is well defined where its parameters, type and body are: its conditions 'Stmt.WellDefinedAt', which its uses have to establish:
  ✓ ∀ (n : Nat), n + 1 ≠ 0
-/
#guard_msgs in
#well_defined_obligations Stmt

/-- warning: 'Stmt' has no well-definedness obligations, the tactic is unused -/
#guard_msgs in
prove_well_defined Stmt by simp

well_defined_iff : Stmt if []

/--
info: Stmt is always well defined
simplified by 'Stmt.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined Stmt

@[well_defined for body]
def BadStmt : Prop := ∀ n : Nat, 10 / n ≤ 10

/--
error: could not prove the equivalence automatically
  BadStmt.WellDefinedAt ↔ True
provide a proof with `well_defined_iff … if … := proof`
-/
#guard_msgs in
well_defined_iff : BadStmt if []

theorem useBadStmt : BadStmt → True := fun _ => trivial

/--
error: could not prove that 'useBadStmt' is well defined, unsolved obligations:
⊢ BadStmt.WellDefinedAt
-/
#guard_msgs in
prove_well_defined useBadStmt

/-! ## `prove_well_defined` on definitions: the type, the definition's own conditions, the value -/

def vec (n : Nat) : Fin (10 / n) → Nat := fun _ => 0

/--
info: well-definedness obligations of 'vec':
  ✗ ∀ (n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations vec

/--
error: could not prove that 'vec' is well defined, unsolved obligations:
n : Nat
⊢ n ≠ 0
-/
#guard_msgs in
prove_well_defined vec

/-! ## `declare_well_defined … for body if` -/

def extDiv (a b : Nat) : Nat := a / b

declare_well_defined (x y : Nat) : extDiv x y for body if [x < 10]

/--
info: extDiv x y is well defined if
  x < 10
  extDiv.WellDefinedAt x y
where extDiv.WellDefinedAt x y unfolds to
  y ≠ 0
-/
#guard_msgs in
#well_defined extDiv

well_defined_iff (x y : Nat) : extDiv x y if [x < 10, y ≠ 0]

/--
info: extDiv 3 4 is well defined if
  3 < 10
  4 ≠ 0
by the pattern
  fun x y ↦ extDiv x y
simplified by 'extDiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined_at extDiv 3 4

/-! ## Errors -/

-- The explicit conditions are elaborated before the predicate is generated.
/-- error: Unknown identifier `c` -/
#guard_msgs in
@[well_defined for body if c ≠ 0]
def badCond (a b : Nat) : Nat := a / b

run_meta if (← getEnv).contains `badCond.WellDefinedAt then throwError "generated"

/--
error: `well_defined for body` can only be applied to a `def` or `abbrev`, but 'opq' is not one
-/
#guard_msgs in
@[well_defined for body if n ≠ 0]
opaque opq (n : Nat) : Nat

def extDiv2 (a b : Nat) : Nat := a / b

/-- error: Unknown identifier `z` -/
#guard_msgs in
declare_well_defined (x y : Nat) : extDiv2 x y for body if [z < 10]

run_meta if (← getEnv).contains `extDiv2.WellDefinedAt then throwError "generated"

-- `if body`, `for body` and `for body if body` (a variable named `body`).
@[well_defined for body if body]
def bodyVar (body : Prop) (a b : Nat) : Nat := a / b

/--
info: bodyVar body a b is well defined if
  body
  bodyVar.WellDefinedAt body a b
where bodyVar.WellDefinedAt body a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined bodyVar

/-! ## `for body` covers the parameters, the type and the body -/

-- The condition comes from the result type ...
@[well_defined for body]
def fbType (n : Nat) : Fin (10 / n + 1) := 0

/--
info: fbType n is well defined if
  fbType.WellDefinedAt n
where fbType.WellDefinedAt n unfolds to
  n ≠ 0
-/
#guard_msgs in
#well_defined fbType

-- ... or from the type of a parameter.
@[well_defined for body]
def fbParam (n : Nat) (x : Fin (10 / n + 1)) : Nat := x

/--
info: fbParam n x is well defined if
  fbParam.WellDefinedAt n x
where fbParam.WellDefinedAt n x unfolds to
  n ≠ 0
-/
#guard_msgs in
#well_defined fbParam

-- Uses have to establish the conditions.
theorem useFbType (n : Nat) (h : n ≠ 0) : fbType n = fbType n := rfl

prove_well_defined useFbType

/-! ## `prove_well_defined`: the type without, the value with the conditions -/

-- The value may assume the conditions, which uses have to establish.
@[well_defined if b ≠ 0]
def specOk (a b : Nat) : Nat := a / b

prove_well_defined specOk

@[well_defined if a < 5]
def specNotCovering (a b : Nat) : Nat := a / b

/--
error: could not prove that 'specNotCovering' is well defined, unsolved obligations:
b : Nat
⊢ b ≠ 0
-/
#guard_msgs in
prove_well_defined specNotCovering

-- The type is written down for all arguments, before any condition is established, ...
@[well_defined if n ≠ 0]
def typeJunk (n : Nat) : Fin (10 / n + 1) := 0

/--
error: could not prove that 'typeJunk' is well defined, unsolved obligations:
n : Nat
⊢ n ≠ 0
-/
#guard_msgs in
prove_well_defined typeJunk

-- ... unless an earlier hypothesis establishes it.
def typeOk (n : Nat) (h : n ≠ 0) : Fin (10 / n + 1) := 0

prove_well_defined typeOk

-- Proofs are not checked (only their statement).
theorem proofOk (a : Nat) : a / 1 = a := Nat.div_one a

prove_well_defined proofOk
