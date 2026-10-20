import WellDefined

/-!
# Regression tests

Tests for bugs found in audits of the library.
-/

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

/-! ## Universe levels occurring only in conditions are rejected -/

def lv (n : Nat) : Nat := n

/--
error: the universe level 'u_1' of the condition
  fun n ↦ Nonempty PUnit
does not occur in the pattern
  fun n ↦ lv n
-/
#guard_msgs in
declare_well_defined (n : Nat) : lv n if [n ≠ 0, Nonempty PUnit]

universe u

/-! ## The attribute can name the universe levels of the declaration -/

@[well_defined if Nonempty (ULift.{u} α)]
def attrUniverse {α : Type u} (x : α) : α := x

/--
info: attrUniverse x is well defined if
  Nonempty (ULift α)
-/
#guard_msgs in
#well_defined attrUniverse

/-! ## Deeply nested conditions and cycles are errors, not silently unchecked -/

-- (Declared with the trusted `declare_well_defined`: the tag would reject the condition of `p8`,
-- whose well-definedness needs `False`.)
def p9 (n : Nat) : Nat := n
def p8 (n : Nat) : Nat := n
def p7 (n : Nat) : Nat := n
def p6 (n : Nat) : Nat := n
def p5 (n : Nat) : Nat := n
def p4 (n : Nat) : Nat := n
def p3 (n : Nat) : Nat := n
def p2 (n : Nat) : Nat := n
def p1 (n : Nat) : Nat := n
def p0 (n : Nat) : Nat := n
declare_well_defined (n : Nat) : p9 n if False
declare_well_defined (n : Nat) : p8 n if p9 n = n
declare_well_defined (n : Nat) : p7 n if p8 n = n
declare_well_defined (n : Nat) : p6 n if p7 n = n
declare_well_defined (n : Nat) : p5 n if p6 n = n
declare_well_defined (n : Nat) : p4 n if p5 n = n
declare_well_defined (n : Nat) : p3 n if p4 n = n
declare_well_defined (n : Nat) : p2 n if p3 n = n
declare_well_defined (n : Nat) : p1 n if p2 n = n
declare_well_defined (n : Nat) : p0 n if p1 n = n

-- The tag checks that the conditions are well defined.
/--
error: could not prove that 'p8'' is well defined assuming its conditions, unsolved obligations:
⊢ False
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations p8'` lists all obligations)
-/
#guard_msgs in
@[well_defined if p9 n = n] def p8' (n : Nat) : Nat := n

theorem usesP0 (n : Nat) : p0 n = n := rfl

/--
error: the well-definedness checks of conditions are nested more than 8 levels deep, at the condition
  p9 n = n
(see `set_option well_defined.maxConditionDepth`)
-/
#guard_msgs in
#well_defined_obligations usesP0

theorem usesP4 (n : Nat) : p4 n = n := rfl

set_option well_defined.autoDischarge false in
/--
info: well-definedness obligations of 'usesP4':
  · False
  · ∀ (n : Nat), p9 n = n
  · ∀ (n : Nat), p8 n = n
  · ∀ (n : Nat), p7 n = n
  · ∀ (n : Nat), p6 n = n
  · ∀ (n : Nat), p5 n = n
-/
#guard_msgs in
#well_defined_obligations usesP4

opaque cyc (n : Nat) : Nat

declare_well_defined (n : Nat) : cyc n if cyc n = 0

theorem usesCyc : cyc 0 = cyc 0 := rfl

/--
error: checking that the condition
  cyc 0 = 0
is well defined depends on itself
-/
#guard_msgs in
#well_defined_obligations usesCyc

def dself (n : Nat) : Nat := n

declare_well_defined (n : Nat) : dself n if DefinedAt dself n

/--
error: checking that the condition
  DefinedAt dself 0
is well defined depends on itself
-/
#guard_msgs in
#check well_defined% dself 0

/-! ## Nullary constants are checked -/

@[well_defined if False] def forbidden : Nat := 0

theorem usesForbidden : forbidden = forbidden := rfl

/--
info: well-definedness obligations of 'usesForbidden':
  ✗ False
-/
#guard_msgs in
#well_defined_obligations usesForbidden

/--
info: False : Prop
-/
#guard_msgs in
#check (well_defined% forbidden)

/-! ## Mutual recursion: a partner without conditions is not silently trusted -/

/--
error: the value of 'fa' uses 'gb' of the same mutual block, which has no well-definedness conditions yet; declare them first with `declare_well_defined`, then tag 'fa' with `attribute [well_defined …] fa`
---
error: could not prove that 'gb' is well defined assuming its conditions, unsolved obligations:
a✝ n : Nat
h : a✝ = n.succ
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations gb` lists all obligations)
-/
#guard_msgs in
mutual
@[well_defined] def fa : Nat → Nat
  | 0 => 0
  | n + 1 => gb n
@[well_defined] def gb : Nat → Nat
  | 0 => 0
  | n + 1 => 10 / n + fa n
end

/-! ## Proofs using `sorry` do not discharge obligations -/

section

local macro_rules | `(tactic| wd_discharger) => `(tactic| sorry)

/--
error: could not prove that 'sd' is well defined assuming its conditions, unsolved obligations:
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations sd` lists all obligations)
-/
#guard_msgs in
@[well_defined] def sd (a b : Nat) : Nat := a / b

end

/-! ## `let` does not make collecting obligations exponential -/

def letblow (a b : Nat) : Nat :=
  let x1 := a / b; let x2 := x1 + x1; let x3 := x2 + x2; let x4 := x3 + x3
  let x5 := x4 + x4; let x6 := x5 + x5; let x7 := x6 + x6; let x8 := x7 + x7
  let x9 := x8 + x8; let x10 := x9 + x9; let x11 := x10 + x10; let x12 := x11 + x11
  let x13 := x12 + x12; let x14 := x13 + x13; let x15 := x14 + x14; let x16 := x15 + x15
  let x17 := x16 + x16; let x18 := x17 + x17; let x19 := x18 + x18; let x20 := x19 + x19
  x20

set_option maxHeartbeats 20000 in
set_option well_defined.autoDischarge false in
/--
info: well-definedness obligations of 'letblow':
  · ∀ (b : Nat), b ≠ 0
-/
#guard_msgs in
#well_defined_obligations letblow

/-! ## `isMarkedAlwaysWellDefined` -/

@[well_defined] def mk (n : Nat) : Nat := n

/--
warning: the pattern
  fun n ↦ mk n
already has other well-definedness conditions; all of them apply
-/
#guard_msgs in
declare_well_defined (n : Nat) : mk n if n ≠ 0

def add2 (a b : Nat) : Nat := a + b

declare_well_defined (a : Nat) : add2 a a if []

run_meta do
  if ← isMarkedAlwaysWellDefined ``mk then throwError "mk"
  if ← isMarkedAlwaysWellDefined ``add2 then throwError "add2"

/-! ## Patterns for partial applications are not hidden by those for full applications -/

def table (n : Nat) : Nat → Nat := fun k => k / (n + 1)

declare_well_defined (n : Nat) : table n if [n ≠ 0]

declare_well_defined (n k : Nat) : table n k if [k < 10]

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

/-! ## Reducible function types -/

abbrev NatFn := Nat → Nat

-- The value is checked at the arguments hidden behind the alias.
/--
error: could not prove that 'aliasBody' is well defined assuming its conditions, unsolved obligations:
a✝ : Nat
⊢ a✝ ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations aliasBody` lists all obligations)
-/
#guard_msgs in
@[well_defined]
def aliasBody : NatFn := fun n => 10 / n

@[well_defined n if n ≠ 0]
def aliasBody' : NatFn := fun n => 10 / n

-- Obligations use the argument names given in the tag.
/--
error: could not prove that 'aliasNamed' is well defined assuming its conditions, unsolved obligations:
n : Nat
h_wd : n < 5
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations aliasNamed` lists all obligations)
-/
#guard_msgs in
@[well_defined n if n < 5]
def aliasNamed : NatFn := fun n => 10 / n

@[well_defined n if n ≠ 1]
def aliasCond : NatFn := fun n => n

/--
info: aliasCond n is well defined if
  n ≠ 1
-/
#guard_msgs in
#well_defined aliasCond

/-! ## `#well_defined` names the arguments like the pattern variables -/

def vg (a b : Nat) : Nat := a + b

section

variable (n : Nat)

-- The pattern is `fun n k ↦ vg k n` (the section variable `n` comes first).
declare_well_defined (k : Nat) : vg k n if k < 5

end

/--
info: vg k n is well defined if
  k < 5
-/
#guard_msgs in
#well_defined vg

/-! ## `bif` assumes the value of the condition in each branch -/

def cb (a b : Nat) : Nat := bif b == 0 then 0 else a / b

/--
info: well-definedness obligations of 'cb':
  ✓ ∀ (b : Nat), (b == 0) = false → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations cb

/-! ## The conditions of a term may depend on the local instances

A pattern can require an instance that the term itself does not mention. The conditions of the
same term must not be reused (from a cache) after such an instance becomes available. -/

class Marker (α : Type) : Prop where

declare_well_defined {α : Type} [Div α] [Zero α] [Marker α] (a b : α) : a / b if b ≠ 0

set_option linter.unusedVariables false in
theorem markerLater {α : Type} [Div α] [Zero α] (a b : α) (h₁ : a / b = a / b) [Marker α]
    (h₂ : a / b = a / b) : True := trivial

/--
info: well-definedness obligations of 'markerLater':
  ✗ ∀ {α : Type} [inst : Div α] [inst_1 : Zero α] (a b : α), a / b = a / b → ∀ [Marker α], b ≠ 0
-/
#guard_msgs in
#well_defined_obligations markerLater

/-! ## Obligations that `wd_discharger` cannot prove are proven by hand -/

-- The obligation is a goal in the context in which it arises (here `n` and `a n ≠ 0`).
@[well_defined by exact Nat.mul_ne_zero ‹_› ‹_›]
def sqDivProp (a : Nat → Nat) : Prop := ∀ n, a n ≠ 0 → 10 / (a n * a n) = 0
