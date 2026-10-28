import WellDefinedOld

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

/-! ## `well_defined_iff`: universe levels -/

universe u v

@[well_defined for body]
def pd {α : Type u} {β : Type v} (_a : α) (_b : β) (n d : Nat) : Nat := n / d

-- An equivalence stated for equal universe levels only applies where they are equal (it used to
-- be applied at all levels, giving ill-typed conditions).
well_defined_iff {α β : Type u} (a : α) (b : β) (n d : Nat) : pd a b n d if d ≠ 0

/--
info: pd 1 2 3 0 is well defined if
  0 ≠ 0
by the pattern
  fun {α} {β} _a _b n d ↦ pd _a _b n d
simplified by 'pd.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined_at pd (1 : Nat) (2 : Nat) 3 0

/--
info: pd 1 Nat 3 0 is well defined if
  pd.WellDefinedAt 1 Nat 3 0
by the pattern
  fun {α} {β} _a _b n d ↦ pd _a _b n d
-/
#guard_msgs in
#well_defined_at pd (1 : Nat) (Nat : Type) 3 0

@[well_defined for body]
def pw (n d : Nat) : Nat := n / d

/--
error: the universe level 'v' of the condition
  fun n d ↦ Nonempty (ULift Nat)
does not occur in the pattern
  fun n d ↦ pw n d
-/
#guard_msgs in
well_defined_iff (n d : Nat) : pw n d if [d ≠ 0, Nonempty (ULift.{v} Nat)] := by
  intro n d; unfold pw.WellDefinedAt; exact ⟨fun h => ⟨h, ⟨⟨0⟩⟩⟩, fun h => h.1⟩

/-! ## `well_defined_iff`: section variables in the conditions -/

@[well_defined for body]
def kd2 (a b : Nat) : Nat := a / b

section

variable (k : Nat)

/--
error: the variable 'k' does not occur in the pattern
  kd2 a b
-/
#guard_msgs in
well_defined_iff (a b : Nat) : kd2 a b if b ≠ 0 ∧ k = k

end

/-! ## `well_defined_iff`: the new conditions may mention the replaced ones

A simplification is applied once (not repeatedly), so this does not loop. -/

well_defined_iff (a b : Nat) : kd2 a b if [kd2.WellDefinedAt a b, kd2.WellDefinedAt a b] := by
  intro a b; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

/--
info: kd2 a b is well defined if
  kd2.WellDefinedAt a b
where kd2.WellDefinedAt a b unfolds to
  b ≠ 0
simplified by 'kd2.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined kd2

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

@[well_defined if False] def p9 (n : Nat) : Nat := n
@[well_defined if p9 n = n] def p8 (n : Nat) : Nat := n
@[well_defined if p8 n = n] def p7 (n : Nat) : Nat := n
@[well_defined if p7 n = n] def p6 (n : Nat) : Nat := n
@[well_defined if p6 n = n] def p5 (n : Nat) : Nat := n
@[well_defined if p5 n = n] def p4 (n : Nat) : Nat := n
@[well_defined if p4 n = n] def p3 (n : Nat) : Nat := n
@[well_defined if p3 n = n] def p2 (n : Nat) : Nat := n
@[well_defined if p2 n = n] def p1 (n : Nat) : Nat := n
@[well_defined if p1 n = n] def p0 (n : Nat) : Nat := n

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

/-! ## `for body` and mutual recursion -/

/--
error: `well_defined for body` cannot be used for the recursive definition 'fa'; state its conditions explicitly
---
error: `well_defined for body` cannot be used for the recursive definition 'gb'; state its conditions explicitly
-/
#guard_msgs in
mutual
@[well_defined for body] def fa : Nat → Nat
  | 0 => 0
  | n + 1 => gb n
@[well_defined for body] def gb : Nat → Nat
  | 0 => 0
  | n + 1 => 10 / n + fa n
end

/-! ## `local` `for body` -/

def lb (a b : Nat) : Nat := a / b

section

local declare_well_defined (a b : Nat) : lb a b for body

/--
info: lb a b is well defined if
  lb.WellDefinedAt a b
where lb.WellDefinedAt a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined lb

end

/-- info: lb a b is always well defined (no conditions are known) -/
#guard_msgs in
#well_defined lb

-- The predicate generated by the `local` declaration is reused.
declare_well_defined (a b : Nat) : lb a b for body

/--
info: lb a b is well defined if
  lb.WellDefinedAt a b
where lb.WellDefinedAt a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined lb

/-! ## Proofs using `sorry` do not discharge obligations -/

section

local macro_rules | `(tactic| wd_discharger) => `(tactic| sorry)

@[well_defined for body] def sd (a b : Nat) : Nat := a / b

/--
info: sd a b is well defined if
  sd.WellDefinedAt a b
where sd.WellDefinedAt a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined sd

end

/-! ## Certificates depend on the `well_defined_iff` lemmas they use -/

@[well_defined for body] def kd (a b : Nat) : Nat := a / b

/--
warning: declaration uses `sorry`
-/
#guard_msgs in
well_defined_iff (a b : Nat) : kd a b if True := sorry

theorem useKd : kd 1 0 = 0 := rfl

prove_well_defined useKd

/--
info: 'useKd.well_defined' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms useKd.well_defined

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

@[well_defined for body]
def aliasBody : NatFn := fun n => 10 / n

/--
info: aliasBody.WellDefinedAt : Nat → Prop
-/
#guard_msgs in
#check aliasBody.WellDefinedAt

/--
info: aliasBody 5 is well defined if
  aliasBody.WellDefinedAt 5
by the pattern
  fun a ↦ aliasBody a
-/
#guard_msgs in
#well_defined_at aliasBody 5

@[well_defined n if n ≠ 1]
def aliasCond : NatFn := fun n => n

/--
info: aliasCond n is well defined if
  n ≠ 1
-/
#guard_msgs in
#well_defined aliasCond

def aliasCmd : NatFn := fun n => 20 / n

declare_well_defined (n : Nat) : aliasCmd n for body

/--
info: aliasCmd n is well defined if
  aliasCmd.WellDefinedAt n
where aliasCmd.WellDefinedAt n unfolds to
  n ≠ 0
-/
#guard_msgs in
#well_defined aliasCmd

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

/-! ## `wd_unfold` unfolds the generated predicate, not a declaration with the same relative name -/

namespace X

@[well_defined for body]
def f (a b : Nat) : Nat := a / b

end X

namespace Y

def X.f.WellDefinedAt (_a _b : Nat) : Prop := False

theorem useF (a b : Nat) (_h : b ≠ 0) : X.f a b ≥ 0 := Nat.zero_le _

/--
info: well-definedness obligations of 'useF':
  ✓ ∀ (a b : Nat), b ≠ 0 → _root_.X.f.WellDefinedAt a b
-/
#guard_msgs in
#well_defined_obligations useF

end Y

/-! ## `#well_defined_status` uses the `pruneContext` setting of the certificate -/

theorem pruned (a b c : Nat) (_hc : c = 1) (_h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

set_option well_defined.pruneContext false in
prove_well_defined pruned

/-- info: 'pruned' is proven well defined by 'pruned.well_defined' -/
#guard_msgs in
#well_defined_status pruned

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

/-! ## Names of `well_defined_iff` theorems do not clash across modules

For a head constant declared in another module (here `HMod.hMod`), the name contains the current
module's name. -/

declare_well_defined (a b : Nat) : a % b if b ≠ 0

well_defined_iff (a b : Nat) : a % b if 0 < b

open Lean in
run_meta do
  let name := `HMod.hMod.wellDefinedAt_iff ++ (← getEnv).mainModule
  unless (← getEnv).contains name do throwError "missing {name}"

/-! ## `#well_defined_obligations` of a `for body` definition after `well_defined_iff`

The obligations of the body are the definition's conditions. Once `well_defined_iff` has proven
them, this is reported (instead of listing them as failing, even if `wd_discharger` cannot prove
them). -/

@[well_defined for body]
def sqDivProp (a : Nat → Nat) : Prop := ∀ n, a n ≠ 0 → 10 / (a n * a n) = 0

/--
info: 'sqDivProp' is well defined where its parameters, type and body are: its conditions 'sqDivProp.WellDefinedAt', which its uses have to establish:
  ✗ ∀ (a : Nat → Nat) (n : Nat), a n ≠ 0 → a n * a n ≠ 0
-/
#guard_msgs in
#well_defined_obligations sqDivProp

well_defined_iff (a : Nat → Nat) : sqDivProp a if [] := by
  intro a; unfold sqDivProp.WellDefinedAt; simp only [iff_true]; intro n h
  exact Nat.mul_ne_zero h h

/--
info: the parameters, type and body of 'sqDivProp' are well defined (proven by 'sqDivProp.wellDefinedAt_iff')
-/
#guard_msgs in
#well_defined_obligations sqDivProp

/-! ## `for body` only reuses `foo.WellDefinedAt` if its explicit conditions are still required

The obligations in `foo.WellDefinedAt` assume the explicit conditions it was generated with. Reusing
it without them (e.g. after a `local` declaration) turned `b ≠ 0 → b ≠ 0` into the only condition
of `a / b`, which certified divisions by zero. -/

def reuseDiv (a b : Nat) : Nat := a / b

section
attribute [local well_defined for body if b ≠ 0] reuseDiv
end

/--
error: cannot reuse 'reuseDiv.WellDefinedAt': its obligations assume the explicit condition
  b ≠ 0
which is not among the conditions given here
-/
#guard_msgs in
attribute [well_defined for body] reuseDiv

/-- info: reuseDiv a b is always well defined (no conditions are known) -/
#guard_msgs in
#well_defined reuseDiv

-- The same through `declare_well_defined`; requiring further conditions is fine.
def reuseDiv2 (a b : Nat) : Nat := a / b

section
local declare_well_defined (a b : Nat) : reuseDiv2 a b for body if [b ≠ 0]
end

/--
error: cannot reuse 'reuseDiv2.WellDefinedAt': its obligations assume the explicit condition
  y ≠ 0
which is not among the conditions given here
-/
#guard_msgs in
declare_well_defined (x y : Nat) : reuseDiv2 x y for body if [x < 10]

declare_well_defined (x y : Nat) : reuseDiv2 x y for body if [x < 10, y ≠ 0]

/--
info: reuseDiv2 x y is well defined if
  x < 10
  y ≠ 0
  reuseDiv2.WellDefinedAt x y
where reuseDiv2.WellDefinedAt x y unfolds to
  y ≠ 0 → y ≠ 0
-/
#guard_msgs in
#well_defined reuseDiv2

/-! ## `#well_defined_obligations` of a `for body if` definition shows the explicit conditions -/

@[well_defined for body if a < 100]
def smallDivObl (a b : Nat) : Nat := a / b

/--
info: 'smallDivObl' is well defined where its explicit conditions
  ∀ (a : Nat), a < 100
and its parameters, type and body are: its conditions 'smallDivObl.WellDefinedAt', which its uses have to establish:
  ✗ ∀ (b : Nat), b ≠ 0
-/
#guard_msgs in
#well_defined_obligations smallDivObl

/-! ## A runtime exception of the discharger is a failed attempt, not an error

`maxRecDepth` and `maxHeartbeats` are runtime exceptions, which `try … catch` does not catch; they
used to abort `#well_defined_obligations` and `prove_well_defined` (found in miniF2F
`amc12a_2003_p1`). -/

section

/-- A tactic that loops by macro expansion, hitting `maxRecDepth`. -/
syntax "wd_loop" : tactic
macro_rules | `(tactic| wd_loop) => `(tactic| wd_loop)
local macro_rules | `(tactic| wd_discharger) => `(tactic| wd_loop)

set_option linter.unusedVariables false in
theorem loopDiv (a b : Nat) (hb : b ≠ 0) : a / b ≤ a := Nat.div_le_self a b

/--
info: well-definedness obligations of 'loopDiv':
  ✗ ∀ (b : Nat), b ≠ 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations loopDiv

/--
error: could not prove that 'loopDiv' is well defined, unsolved obligations:
b : Nat
hb : b ≠ 0
⊢ b ≠ 0
-/
#guard_msgs in
prove_well_defined loopDiv

prove_well_defined loopDiv by exact hb

end

/-! ## An obligation mentioning no variable keeps the branch conditions it lies in

Pruning keeps the hypotheses sharing a variable with an obligation. An obligation like `False`
(the condition of `panic!`) shares none, so all branch conditions used to be dropped, leaving the
unprovable `False` even in an unreachable branch (found tagging `panic` in the mirror of core). -/

section

set_option linter.unusedVariables false

/-- Always junk, like `panic!`. -/
def unreachable (n : Nat) : Nat := n

declare_well_defined (n : Nat) : unreachable n if False

-- The guard `n < 0` is contradictory, so the obligation holds.
theorem unreachableIf (n : Nat) : (if n < 0 then unreachable 0 else n) = n := by simp

/--
info: well-definedness obligations of 'unreachableIf':
  ✓ ∀ (n : Nat), n < 0 → False
-/
#guard_msgs in
#well_defined_obligations unreachableIf

prove_well_defined unreachableIf

-- The same for `dite`, `cond` and `match`.
theorem unreachableDite (n : Nat) : (if h : n < 0 then unreachable 0 else n) = n := by simp

/--
info: well-definedness obligations of 'unreachableDite':
  ✓ ∀ (n : Nat), n < 0 → False
-/
#guard_msgs in
#well_defined_obligations unreachableDite

theorem unreachableCond (n : Nat) : cond (decide (n < 0)) (unreachable 0) n = n := by simp

/--
info: well-definedness obligations of 'unreachableCond':
  ✓ ∀ (n : Nat), decide (n < 0) = true → False
-/
#guard_msgs in
#well_defined_obligations unreachableCond

theorem unreachableMatch (n : Nat) :
    (match n, n + 1 with | _, 0 => unreachable 0 | m, _ + 1 => m) = n := by
  split <;> simp_all

/--
info: well-definedness obligations of 'unreachableMatch':
  ✓ ∀ (n x : Nat), n = x → n + 1 = 0 → False
-/
#guard_msgs in
#well_defined_obligations unreachableMatch

-- A reachable branch is still flagged.
theorem reachableIf (n : Nat) : (if n = 0 then unreachable 0 else n) ≤ n := by
  split <;> simp [unreachable]

/--
info: well-definedness obligations of 'reachableIf':
  ✗ ∀ (n : Nat), n = 0 → False
-/
#guard_msgs in
#well_defined_obligations reachableIf

-- Outside of branches, an obligation mentioning no variable stays as it is.
theorem closedDiv (n : Nat) (h : 0 < n) : n / 2 ≤ n := Nat.div_le_self n 2

/--
info: well-definedness obligations of 'closedDiv':
  ✓ 2 ≠ 0
-/
#guard_msgs in
#well_defined_obligations closedDiv

end

/-! ## An argument whose type matches the parameter type only up to unfolding

Pattern arguments are matched up to reducible-and-instances transparency, and Lean then also
checked the type of each assigned pattern variable at that transparency. An argument
`v : Fin 3 → Nat` for a parameter of type `MyZMod 3 → Nat` (accepted by the elaborator, which
unfolds `MyZMod 3` to `Fin 3`) failed that check, so the pattern did not match and the obligation
was silently dropped (found in Green's problem 57: `![…] : Fin 3 → ℂ` at `ZMod 3 → ℂ`). -/

section

set_option linter.unusedVariables false

/-- A type family defined by pattern matching, like `ZMod`. -/
def MyZMod : Nat → Type
  | 0 => Int
  | n + 1 => Fin (n + 1)

/-- A function whose second parameter has a type depending on the first. -/
def tyArg (G : Type) (a : G → Nat) (n : Nat) : Nat := n

declare_well_defined (G : Type) (a : G → Nat) (n : Nat) : tyArg G a n if [n ≠ 0]

/-- A vector of the unfolded type `Fin 3 → Nat`. -/
def vec3 : Fin 3 → Nat := fun _ => 0

/--
info: tyArg (MyZMod 3) vec3 0 is well defined if
  0 ≠ 0
by the pattern
  fun G a n ↦ tyArg G a n
-/
#guard_msgs in
#well_defined_at tyArg (MyZMod 3) vec3 0

theorem tyArgUnfolded (n : Nat) : tyArg (MyZMod 3) vec3 n = n := rfl

/--
info: well-definedness obligations of 'tyArgUnfolded':
  ✗ ∀ (n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations tyArgUnfolded

end

/-! ## `@[well_defined for body]` does not break `unfold` of an unapplied constant

Generating the predicate unfolded the definition with its equation `eq_def`, which was created
for non-recursive definitions as well. With `eq_def` present, `unfold f` rewrites with it, so it
failed on an unapplied `f` (`List.map f l`; found in the Arxiv benchmark, `ArithmeticSumS`). -/

section

/-- A non-recursive definition with a condition. -/
@[well_defined for body]
def halfOf (k : Nat) : Nat := 10 / k

example : List.map halfOf [5] = [2] := by unfold halfOf; rfl

/--
info: halfOf k is well defined if
  halfOf.WellDefinedAt k
where halfOf.WellDefinedAt k unfolds to
  k ≠ 0
-/
#guard_msgs in
#well_defined halfOf

end
