module

public import WellDefined

/-! Tests for the `well_defined` attribute and `declare_well_defined` that only need core Lean. -/

@[expose] public section

open Lean Elab Command Meta in
/-- Test helper: print the result of `wellDefinedConditionsAt?` on a term. -/
elab "#wd_conds " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  match ← WellDefined.wellDefinedConditionsAt? (← instantiateMVars e) with
  | none => logInfo "none"
  | some cs => logInfo m!"{cs}"

/-! ## Basic usage -/

@[well_defined if [b ≠ 0]]
def myDiv (a b : Nat) : Nat := a / b

/--
info: myDiv a b is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined myDiv

-- `well_defined% e` is the proposition that `e` is well defined.
example : well_defined% myDiv 6 3 := by decide
example : ¬ well_defined% myDiv 6 0 := by decide
example (a b : Nat) (h : well_defined% myDiv a b) : 0 < b := Nat.pos_of_ne_zero h

/-! ## Several conditions -/

@[well_defined if [b ≤ a, a < 100]]
def mySub (a b : Nat) : Nat := a - b

/--
info: mySub a b is well defined if
  b ≤ a
  a < 100
-/
#guard_msgs in
#well_defined mySub

example : (well_defined% mySub 5 3) ↔ 3 ≤ 5 ∧ 5 < 100 := Iff.rfl
example (a b : Nat) (h : well_defined% mySub a b) : mySub a b + b = a :=
  Nat.sub_add_cancel h.1

/-! ## Implicit and instance arguments, universe polymorphism -/

@[well_defined if [xs ≠ []]]
def myHead {α : Type _} [Inhabited α] (xs : List α) : α := xs.headD default

/--
info: myHead xs is well defined if
  xs ≠ []
-/
#guard_msgs in
#well_defined myHead

example : well_defined% myHead [1, 2] := by simp

/-! ## `abbrev` -/

@[well_defined if [n ≠ 0]]
abbrev myPred (n : Nat) : Nat := n - 1

/--
info: myPred n is well defined if
  n ≠ 0
-/
#guard_msgs in
#well_defined myPred

-- The pattern `myPred n` does not match the unfolded form `x - 1`.
/-- info: none -/
#guard_msgs in
#wd_conds fun x : Nat => x - 1

/-! ## No conditions, and conditions not mentioning the arguments -/

@[well_defined]
def total (n : Nat) : Nat := n

/-- info: total n is always well defined -/
#guard_msgs in
#well_defined total

example : well_defined% total 7 := trivial

-- `@[well_defined]` without conditions records that `total` was reviewed as always well defined;
-- an untagged declaration is treated the same way, but not marked.
def total2 (n : Nat) : Nat := n + 1

/-- info: total2 n is always well defined (no conditions are known) -/
#guard_msgs in
#well_defined total2

open Lean in
run_meta do
  unless ← WellDefined.isMarkedAlwaysWellDefined ``total do throwError "total"
  if ← WellDefined.isMarkedAlwaysWellDefined ``total2 then throwError "total2"
  if ← WellDefined.isMarkedAlwaysWellDefined ``myDiv then throwError "myDiv"
  if ← WellDefined.isMarkedAlwaysWellDefined ``Nat.succ then throwError "Nat.succ"

@[well_defined if [2 + 2 = 4]]
def constCond (n : Nat) : Nat := n

/--
info: constCond n is well defined if
  2 + 2 = 4
-/
#guard_msgs in
#well_defined constCond

/-! ## Point-free definitions and declarations after the fact: `declare_well_defined` -/

def myDiv' : Nat → Nat → Nat := Nat.div

declare_well_defined (n d : Nat) : myDiv' n d if [d ≠ 0, n < 1000]

/--
info: myDiv' 10 2 is well defined if
  2 ≠ 0
  10 < 1000
by the pattern
  fun n d ↦ myDiv' n d
-/
#guard_msgs in
#well_defined_at myDiv' 10 2

example : well_defined% myDiv' 10 2 := by decide

def headOr {α : Type} (d : α) : List α → α := fun xs => xs.headD d

declare_well_defined {α : Type} (d : α) (xs : List α) : headOr d xs if [xs ≠ []]

/-- info: [[1] ≠ []] -/
#guard_msgs in
#wd_conds headOr 0 [1]

/-! ## Naming the arguments of point-free definitions -/

@[well_defined n if n ≠ 0]
def recipLike : Nat → Nat := fun n => 10 / n

/--
info: recipLike n is well defined if
  n ≠ 0
-/
#guard_msgs in
#well_defined recipLike

-- `_` keeps an argument's name.
@[well_defined _ d if d ≠ 0]
def divLike : Nat → Nat → Nat := Nat.div

/-- info: [2 ≠ 0] -/
#guard_msgs in
#wd_conds divLike 7 2

/--
error: too many argument names: 'e7' has only 1 explicit argument(s), but 2 name(s) were given
-/
#guard_msgs in
@[well_defined x y if x ≠ 0]
def e7 : Nat → Nat := id

/-! ## A single condition can be given without brackets -/

@[well_defined if b ≠ 0]
def myDiv2 (a b : Nat) : Nat := a / b

/--
info: myDiv2 a b is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined myDiv2

def pred2 (n : Nat) : Nat := n - 1

declare_well_defined (n : Nat) : pred2 n if 1 ≤ n

/-- info: [1 ≤ 5] -/
#guard_msgs in
#wd_conds pred2 5

-- A single condition starting with a list literal needs the brackets.
def firstOr (xs : List Nat) : Nat := xs.headD 0

declare_well_defined (xs : List Nat) : firstOr xs if [[] ≠ xs]

/-- info: [[] ≠ [1]] -/
#guard_msgs in
#wd_conds firstOr [1]

/-! ## `wellDefinedConditionsAt?` -/

/-- info: [2 + 1 ≠ 0] -/
#guard_msgs in
#wd_conds myDiv 5 (2 + 1)

/-- info: [[1, 2] ≠ []] -/
#guard_msgs in
#wd_conds myHead [1, 2]

/-- info: [3 ≤ 5, 5 < 100] -/
#guard_msgs in
#wd_conds mySub 5 3

/-- info: [] -/
#guard_msgs in
#wd_conds total 3

-- Partial applications and functions without conditions give `none`.
/-- info: none -/
#guard_msgs in
#wd_conds myDiv 5

/-- info: none -/
#guard_msgs in
#wd_conds Nat.succ 3

/-! ## Several declarations for the same term: all conditions apply -/

@[well_defined if [a ≠ 0]]
def e4 (a : Nat) : Nat := a

-- The same conditions again are merged silently ...
declare_well_defined (a : Nat) : e4 a if [a ≠ 0]

-- ... different ones give a warning, and are added.
/--
warning: the pattern
  fun a ↦ e4 a
already has other well-definedness conditions; all of them apply
-/
#guard_msgs in
declare_well_defined (a : Nat) : e4 a if [a < 10]

/--
info: e4 a is well defined if
  a ≠ 0
  a < 10
-/
#guard_msgs in
#well_defined e4

/-! ## `local` and `scoped` -/

section

@[local well_defined if [a ≠ 0]]
def e6 (a : Nat) : Nat := a

/--
info: e6 a is well defined if
  a ≠ 0
-/
#guard_msgs in
#well_defined e6

end

/-- info: e6 a is always well defined (no conditions are known) -/
#guard_msgs in
#well_defined e6

/-! ## Errors -/

/-- error: Unknown identifier `c` -/
#guard_msgs in
@[well_defined if [c ≠ 0]] def e1 (a : Nat) : Nat := a

/--
error: Type mismatch
  a
has type
  Nat
but is expected to have type
  Prop
-/
#guard_msgs in
@[well_defined if [a]] def e2 (a : Nat) : Nat := a

/--
error: a theorem has no well-definedness conditions; `@[well_defined]` checks that its statement is well defined
-/
#guard_msgs in
@[well_defined if [True]] theorem e3 : True := trivial

/--
error: `well_defined` can only be applied to a `def`, `abbrev`, `theorem`, `opaque`, `axiom` or constructor, but 'Nat.rec' is not one
-/
#guard_msgs in
attribute [well_defined] Nat.rec

-- Declarations of other modules need `declare_well_defined`.
/--
error: `well_defined` can only be applied to declarations of the current module; use `declare_well_defined (x : α) … : Nat.succ x … if [...]` instead
-/
#guard_msgs in
attribute [well_defined if [n ≠ 0]] Nat.succ

/-- info: n.succ is always well defined (no conditions are known) -/
#guard_msgs in
#well_defined Nat.succ

-- `well_defined` is not a reserved keyword.
def well_defined : Nat := 1
