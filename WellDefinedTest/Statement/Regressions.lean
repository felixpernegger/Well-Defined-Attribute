module

public import WellDefined

/-!
# Regression tests

Tests for bugs found in audits of the library.
-/

@[expose] public section

open WellDefined Lean

-- Untagged definitions are tested on purpose (the linter has its own tests in `Linter.lean`).
set_option linter.wellDefined.untagged false
-- Patterns of these tests are not always proven (the check has its own tests).
set_option linter.wellDefined.trusted false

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

-- (Declared with `declare_well_defined trusted`: the check would reject the condition of `p8`,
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
declare_well_defined trusted (n : Nat) : p9 n if False
declare_well_defined trusted (n : Nat) : p8 n if p9 n = n
declare_well_defined trusted (n : Nat) : p7 n if p8 n = n
declare_well_defined trusted (n : Nat) : p6 n if p7 n = n
declare_well_defined trusted (n : Nat) : p5 n if p6 n = n
declare_well_defined trusted (n : Nat) : p4 n if p5 n = n
declare_well_defined trusted (n : Nat) : p3 n if p4 n = n
declare_well_defined trusted (n : Nat) : p2 n if p3 n = n
declare_well_defined trusted (n : Nat) : p1 n if p2 n = n
declare_well_defined trusted (n : Nat) : p0 n if p1 n = n

-- The tag checks that the conditions are well defined.
/--
error: could not prove that 'p8'' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ False
(prove them with `@[well_defined … by tac]`)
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
info: usesP4 n is well defined if
  False
  p9 n = n
  p8 n = n
  p7 n = n
  p6 n = n
  p5 n = n
-/
#guard_msgs in
#well_defined_obligations usesP4

opaque cyc (n : Nat) : Nat

declare_well_defined trusted (n : Nat) : cyc n if cyc n = 0

theorem usesCyc : cyc 0 = cyc 0 := rfl

/--
error: checking that the condition
  cyc 0 = 0
is well defined depends on itself
-/
#guard_msgs in
#well_defined_obligations usesCyc

def dself (n : Nat) : Nat := n

declare_well_defined (n : Nat) : dself n if DefinedAt (dself n)

/--
error: checking that the condition
  DefinedAt (dself 0)
is well defined depends on itself
-/
#guard_msgs in
#check well_defined% dself 0

/-! ## Nullary constants are checked -/

@[well_defined if False] def forbidden : Nat := 0

theorem usesForbidden : forbidden = forbidden := rfl

/--
info: usesForbidden is well defined if
  False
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
error: the value of 'fa' uses 'gb' of the same mutual block, which has no well-definedness conditions yet; declare them first with `declare_well_defined trusted`, then tag 'fa' with `attribute [well_defined …] fa`
---
error: could not prove that 'gb' is well defined assuming its conditions, unsolved obligations:
a✝ n : Nat
h : a✝ = n.succ
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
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
a b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined] def sd (a b : Nat) : Nat := a / b

end

/-! ## `let` does not make collecting obligations exponential -/

set_option maxHeartbeats 20000 in
@[well_defined if b ≠ 0]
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
info: letblow a b is well defined if
  b ≠ 0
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
(prove them with `@[well_defined … by tac]`)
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
(prove them with `@[well_defined … by tac]`)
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

@[well_defined]
def cb (a b : Nat) : Nat := bif b == 0 then 0 else a / b

-- The certificate shows the obligation of the `else` branch, which assumes `(b == 0) = false`.
/-- info: cb.well_defined (a b : Nat) (h : (b == 0) = false) : b ≠ 0 -/
#guard_msgs in
#check cb.well_defined

/-! ## The conditions of a term may depend on the local instances

A pattern can require an instance that the term itself does not mention. The conditions of the
same term must not be reused (from a cache) after such an instance becomes available. -/

class Marker (α : Type) : Prop where

declare_well_defined {α : Type} [Div α] [Zero α] [Marker α] (a b : α) : a / b if b ≠ 0

set_option linter.unusedVariables false in
theorem markerLater {α : Type} [Div α] [Zero α] (a b : α) (h₁ : a / b = a / b) [Marker α]
    (h₂ : a / b = a / b) : True := trivial

/--
info: markerLater a b h₁ h₂ is well defined if
  a / b = a / b → ∀ [Marker α], b ≠ 0
-/
#guard_msgs in
#well_defined_obligations markerLater

/-! ## Obligations that `wd_discharger` cannot prove are proven by hand -/

-- The obligation is a goal in the context in which it arises (here `n` and `a n ≠ 0`).
@[well_defined by exact Nat.mul_ne_zero ‹_› ‹_›]
def sqDivProp (a : Nat → Nat) : Prop := ∀ n, a n ≠ 0 → 10 / (a n * a n) = 0

/-! ## An argument whose type matches the parameter type only up to unfolding

Pattern arguments are matched up to reducible-and-instances transparency, and Lean then also
checked the type of each assigned pattern variable at that transparency. An argument
`v : Fin 3 → Nat` for a parameter of type `MyZMod 3 → Nat` (accepted by the elaborator, which
unfolds `MyZMod 3` to `Fin 3`) failed that check, so the pattern did not match and the obligation
was silently dropped (found in the old design, Green's problem 57: `![…] : Fin 3 → ℂ` at
`ZMod 3 → ℂ`). -/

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
info: tyArgUnfolded n is well defined if
  n ≠ 0
-/
#guard_msgs in
#well_defined_obligations tyArgUnfolded

end

/-! ## `@[well_defined]` does not break `unfold` of an unapplied constant

Checking a definition unfolded it with its equation `eq_def`, which was created for non-recursive
definitions as well. With `eq_def` present, `unfold f` rewrites with it, so it failed on an
unapplied `f` (`List.map f l`; found in the old design, Arxiv benchmark `ArithmeticSumS`). -/

section

/-- A non-recursive definition with a condition. -/
@[well_defined if k ≠ 0]
def halfOf (k : Nat) : Nat := 10 / k

example : List.map halfOf [5] = [2] := by unfold halfOf; rfl

end

/-! ## A runtime exception of the discharger is a failed attempt, not an error

`maxRecDepth` and `maxHeartbeats` are runtime exceptions, which `try … catch` does not catch; they
used to abort `#well_defined_obligations` and `@[well_defined]` (found in the old design, miniF2F
`amc12a_2003_p1`). -/

section

/-- A tactic that loops by macro expansion, hitting `maxRecDepth`. -/
syntax "wd_loop" : tactic
macro_rules | `(tactic| wd_loop) => `(tactic| wd_loop)
local macro_rules | `(tactic| wd_discharger) => `(tactic| wd_loop)

set_option linter.unusedVariables false in
theorem loopDiv (a b : Nat) (hb : b ≠ 0) : a / b ≤ a := Nat.div_le_self a b

/--
info: loopDiv a b hb is always well defined
-/
#guard_msgs in
#well_defined_obligations loopDiv

/--
error: could not prove that 'loopDiv' is well defined assuming its conditions, unsolved obligations:
a b : Nat
hb : b ≠ 0
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations loopDiv` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] loopDiv

set_option linter.unusedVariables false in
theorem loopDiv' (a b : Nat) (hb : b ≠ 0) : a / b ≤ a := Nat.div_le_self a b

attribute [well_defined by exact hb] loopDiv'

end

/-! ## An obligation mentioning no variable keeps the branch conditions it lies in

Pruning the context of obligations (removed since) kept the hypotheses sharing a variable with an
obligation. An obligation like `False` (the condition of `panic!`) shares none, so all branch
conditions used to be dropped, leaving the unprovable `False` even in an unreachable branch (found
in the old design, tagging `panic` in the mirror of core). -/

section

set_option linter.unusedVariables false

/-- Always junk, like `panic!`. -/
def unreachable (n : Nat) : Nat := n

declare_well_defined (n : Nat) : unreachable n if False

-- The guard `n < 0` is contradictory, so the obligation holds.
theorem unreachableIf (n : Nat) : (if n < 0 then unreachable 0 else n) = n := by simp

/--
info: unreachableIf n is well defined if
  n < 0 → False
-/
#guard_msgs in
#well_defined_obligations unreachableIf

attribute [well_defined] unreachableIf

-- The same for `dite`, `cond` and `match`.
theorem unreachableDite (n : Nat) : (if h : n < 0 then unreachable 0 else n) = n := by simp

/--
info: unreachableDite n is well defined if
  n < 0 → False
-/
#guard_msgs in
#well_defined_obligations unreachableDite

theorem unreachableCond (n : Nat) : cond (decide (n < 0)) (unreachable 0) n = n := by simp

/--
info: unreachableCond n is well defined if
  decide (n < 0) = true → False
-/
#guard_msgs in
#well_defined_obligations unreachableCond

theorem unreachableMatch (n : Nat) :
    (match n, n + 1 with | _, 0 => unreachable 0 | m, _ + 1 => m) = n := by
  split <;> simp_all

/--
info: unreachableMatch n is well defined if
  ∀ (x : Nat), n = x → n + 1 = 0 → False
-/
#guard_msgs in
#well_defined_obligations unreachableMatch

-- A reachable branch is still flagged.
theorem reachableIf (n : Nat) : (if n = 0 then unreachable 0 else n) ≤ n := by
  split <;> simp [unreachable]

/--
info: reachableIf n is well defined if
  n = 0 → False
-/
#guard_msgs in
#well_defined_obligations reachableIf

-- Outside of branches, an obligation mentioning no variable keeps its context too.
theorem closedDiv (n : Nat) (h : 0 < n) : n / 2 ≤ n := Nat.div_le_self n 2

/--
info: closedDiv n h is well defined if
  0 < n → 2 ≠ 0
-/
#guard_msgs in
#well_defined_obligations closedDiv

end

/-! ## A condition delegating to `DefinedAt` is not checked again

The condition of a consumer may use the consumer itself (`Filter.Eventually p l` needs
`∀ᶠ x in l, DefinedAt (p x)`); checking it again at a use never ended ("depends on itself"). A
delegation whose `DefinedAt`s all become `True` is no obligation. -/

section

/-- A consumer like `Filter.Eventually`, whose condition uses itself. -/
def AllOf (s : List Nat) (p : Nat → Prop) : Prop := ∀ x ∈ s, p x

declare_well_defined trusted (s : List Nat) (p : Nat → Prop) : AllOf s p if
    [AllOf s fun x => DefinedAt (p x)]

theorem allOfDiv : AllOf [1, 2] fun x => 2 / x ≤ 2 := fun x _ => Nat.div_le_self 2 x

/--
info: allOfDiv is well defined if
  AllOf [1, 2] fun x ↦ x ≠ 0
-/
#guard_msgs in
#well_defined_obligations allOfDiv

theorem allOfTotal : AllOf [1, 2] fun x => x ≤ x := fun x _ => Nat.le_refl x

/--
info: allOfTotal is always well defined
-/
#guard_msgs in
#well_defined_obligations allOfTotal

-- A consumer like `tsum`, whose condition (like `Summable f`) delegates to `DefinedAt` for an
-- argument that it requires everywhere anyway: checking the condition asks nothing more of it.

/-- A consumer like `tsum`. -/
def firstOf (p : Nat → Prop) : Prop := p 0

declare_well_defined (p : Nat → Prop) : firstOf p if [AllOf [1, 2] p]

theorem firstOfDiv : firstOf fun x => 2 / x ≤ 2 := Nat.div_le_self 2 0

/--
info: firstOfDiv is well defined if
  ∀ (x : Nat), x ≠ 0
  AllOf [1, 2] fun x ↦ 2 / x ≤ 2
-/
#guard_msgs in
#well_defined_obligations firstOfDiv

end

/-! ## Obligations keep the instances of the context

Pruning the context of obligations (removed since) kept only the hypotheses (propositions) sharing
a variable with an obligation, so instances like `[LocallyFiniteOrderBot β]` were dropped from the
goal although proving it needs them (found proving the mirror's `trusted` tags, e.g.
`Set.partialDensity`). -/

section

/-- `n` is positive, as an instance that is not a proposition (without `: Type`, the class
would be a `Prop`). -/
class PosNat (n : Nat) : Type where
  /-- `n` is positive. -/
  pos : 0 < n

/-- Junk at `0`. -/
def junkAtZero (n : Nat) : Nat := n

declare_well_defined (n : Nat) : junkAtZero n if 0 < n

-- The obligation `0 < n` follows only from the instance.
#guard_msgs in
@[well_defined by exact PosNat.pos]
def junkAtZeroPos (n : Nat) [PosNat n] : Nat := junkAtZero n

end

/-! ## Obligations keep the hypotheses that imply them only through a `∀`

Pruning the context of obligations (removed since) kept only the hypotheses sharing a free
variable with an obligation, so a condition `x > 0 → ∀ d, … → d ≠ 0` was dropped from the
obligation `d ≠ 0` of the body: its `d` is bound (found in the benchmarks, e.g. Erdős 206, where
34 files switched pruning off). -/

#guard_msgs in
/-- Junk at even `d`: only the condition rules them out. -/
@[well_defined if [x > 0 → ∀ d : Nat, d % 2 = 0 → d ≠ 0]]
def evenDiv (x : Nat) : Prop := x > 0 → ∀ d : Nat, d % 2 = 0 → 7 / d = 0


/-! ## Overlapping `match` arms know that the earlier patterns did not match

An alternative of a `match` only assumed that the discriminants equal its patterns, not that the
earlier, overlapping patterns did not match, so a recursive call `lastOf l` in the arm `_ :: l`
(after `[a]`) needed `l ≠ []` without knowing it, and a fallthrough arm `_, _` could not use that
the other arms did not apply (finding F20 of the old audit; seen in the mirror's `List.dropLast`,
`List.getLastI` and `List.get!Internal`). The hypotheses come from the matcher's splitter. -/

section

#guard_msgs in
/-- The last element, by recursion with overlapping arms. -/
@[well_defined l if l ≠ []]
def lastOf : List Nat → Nat
  | [a] => a
  | _ :: l => lastOf l
  | [] => 0

/-- Never reached when called correctly. -/
def stuck (n : Nat) : Nat := n

declare_well_defined (n : Nat) : stuck n if False

#guard_msgs in
/-- The `i`-th element; the fallthrough arm is unreachable for `i < l.length`: the other arms did
not match. -/
@[well_defined if i < l.length by cases l <;> cases i <;> subst_vars <;> simp_all]
def getOr (l : List Nat) (i : Nat) : Nat :=
  match l, i with
  | a :: _, 0 => a
  | _ :: l, i + 1 => getOr l i
  | _, _ => stuck 0

end

/-! ## Pointwise operations on functions are checked at the point

`(f * g) x` (an operation on functions, applied to a point) was checked like any application: its
function arguments `f`, `g` had to be well defined everywhere, not only at `x` (seen in the mirror's
`logDeriv f x`, which unfolds to `(deriv f / f) x`). It is unfolded to `f x * g x`. -/

section

/-- Pointwise multiplication of functions. -/
local instance : Mul (Nat → Nat) := ⟨fun f g x => f x * g x⟩

#guard_msgs in
/-- `10 / x`, written pointwise. -/
@[well_defined if x ≠ 0]
def tenDivAt (x : Nat) : Nat := ((fun y => 10 / y : Nat → Nat) * (id : Nat → Nat) : Nat → Nat) x

end

/-! ## A `let` value is checked where it is used, under its guards

The value of a `let` was checked at the `let`, before the guards around its uses, so
`let r := n - k; if k ≤ n then r else 0` needed `k ≤ n` everywhere: a condition false for almost
every argument, so such a definition could only fail its own check (seen in the benchmarks, OEIS
325046 and 300997). `let x := v; b` is checked as `b[v/x]`. -/

section

/-- Truncated subtraction, tagged so that its junk is visible. -/
def tsub (n k : Nat) : Nat := n - k

declare_well_defined (n k : Nat) : tsub n k if [k ≤ n]

#guard_msgs in
/-- The `let` comes before the guard. -/
@[well_defined]
def letGuard (n k : Nat) : Nat :=
  let r := tsub n k
  if k ≤ n then r else 0

#guard_msgs in
/-- An unused `let` value needs nothing. -/
@[well_defined]
def letUnused (n : Nat) : Nat :=
  let _r := tsub 0 n
  n

/--
error: could not prove that 'letUsed' is well defined assuming its conditions, unsolved obligations:
n k : Nat
h : ¬k ≤ n
⊢ k ≤ n
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
/-- A `let` value used outside the guard still needs its conditions (in the `else` branch). -/
@[well_defined]
def letUsed (n k : Nat) : Nat :=
  let r := tsub n k
  if k ≤ n then r else r + 1

end

/-! ## A function that is not a `fun` has to be well defined everywhere, wherever it occurs

Only arguments were eta-expanded: the body of a `fun`, a branch or the value of a point-free
definition could be a partial function, or a partial application of one. -/

namespace Review

@[well_defined if n ≠ 0] def inv (n : Nat) : Nat := 10 / n
@[well_defined if b ≠ 0] def dv (a b : Nat) : Nat := a / b
def app2 (F : Nat → Nat → Nat) (a b : Nat) : Nat := F a b

theorem la1 : app2 (fun _ => inv) 0 0 = 0 := sorry
theorem la2 : app2 (fun a => dv a) 1 0 = 0 := sorry
theorem la3 (b : Bool) : (match b with | true => inv | false => id) 0 = 0 := sorry

/--
info: la1 is well defined if
  ∀ (x n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations la1

/--
info: la2 is well defined if
  ∀ (a b : Nat), b ≠ 0
-/
#guard_msgs in
#well_defined_obligations la2

/--
info: la3 b is well defined if
  b = true → 0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations la3

def Fn := Nat → Nat

/--
error: could not prove that 'pick' is well defined assuming its conditions, unsolved obligations:
b : Bool
h : b = true
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined] def pick (b : Bool) : Fn := if b then inv else id

/-! ## `DefinedAt` of a partial application asks for it everywhere -/

@[well_defined if DefinedAt (f 1)] def pa (f : Nat → Nat → Nat) : Nat := f 1 0
@[well_defined if DefinedAt f] def useAll (f : Nat → Nat) (l : List Nat) := l.map f

theorem usePa : pa dv = 0 := sorry
theorem useAll1 (l : List Nat) : useAll inv l = [] := sorry

/--
info: usePa is well defined if
  ∀ (b : Nat), b ≠ 0
-/
#guard_msgs in
#well_defined_obligations usePa

/--
info: useAll1 l is well defined if
  ∀ (n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations useAll1

/-! ## A `let`, `show` or annotation at the head of an application is not a term of its own -/

theorem lh1 : (let g := inv; g) 0 = 0 := sorry
theorem lh2 : (show Nat → Nat from inv) 0 = 0 := sorry
theorem lh3 (l : List Nat) : l.map (show Nat → Nat from inv) = [] := sorry

/--
info: lh1 is well defined if
  0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations lh1

/--
info: lh2 is well defined if
  0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations lh2

/--
info: lh3 l is well defined if
  ∀ (n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations lh3

/-! ## Delegation is per variable of the pattern, not per expression

`op inv inv s` skipped the second `inv`, which the conditions do not delegate. -/

def op (f g : Nat → Nat) (s : List Nat) : Nat := (s.map f).sum + g 0
declare_well_defined trusted (f g : Nat → Nat) (s : List Nat) :
  op f g s if [∀ x, x ∈ s → DefinedAt (f x)]

theorem dl1 (s : List Nat) : op inv (fun x => x) s = 0 := sorry
theorem dl2 (s : List Nat) : op inv inv s = 0 := sorry

/--
info: dl1 s is well defined if
  ∀ (x : Nat), x ∈ s → x ≠ 0
-/
#guard_msgs in
#well_defined_obligations dl1

/--
info: dl2 s is well defined if
  ∀ (n : Nat), n ≠ 0
-/
#guard_msgs in
#well_defined_obligations dl2

/-! ## A recursive definition whose type is a function type only up to unfolding

Its value fell back to the compiled recursion, which hides the body. -/

def RF := Nat → Nat
def recF : RF
  | 0 => 0
  | n + 1 => 10 / n + recF n

/--
error: could not prove that 'recF' is well defined assuming its conditions, unsolved obligations:
a✝ n : Nat
h : a✝ = n.succ
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
attribute [well_defined] recF

/-! ## The value of an `opaque` and of a `partial def` is checked -/

/--
error: could not prove that 'oq' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined] opaque oq (n : Nat) : Nat := 10 / n

partial def pd (n : Nat) : Nat := if n = 0 then 10 / n else pd (n - 1)

/--
error: could not prove that 'pd' is well defined assuming its conditions, unsolved obligations:
n : Nat
h : n = 0
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
attribute [well_defined] pd

/--
error: the body of the `partial def` 'pd2' is not available while it is being declared; tag it afterwards, with `attribute [well_defined …] pd2`
-/
#guard_msgs in
@[well_defined] partial def pd2 (n : Nat) : Nat := if n = 0 then 10 / n else pd2 (n - 1)

/-! ## `(if c then f else g) a` keeps its guards; `&&` and `||` short-circuit -/

@[well_defined] def ov1 (n m : Nat) : Nat := (if n ≠ 0 then fun k => k / n else fun k => k) m
@[well_defined] def ov2 (n m : Nat) : Nat := (if _h : n ≠ 0 then (· / n) else id) m
@[well_defined] def ov3 (x : Nat) : Bool := x != 0 && 10 / x == 1
@[well_defined] def ov4 (x : Nat) : Bool := x == 0 || 10 / x == 1

/-! ## A tag of notation is checked against the body of the instance

The check stopped at `Div.div x y`, which is untagged. -/

structure Foo where
  /-- The value. -/
  v : Nat

instance instDivFoo : Div Foo := ⟨fun a b => ⟨a.1 / b.1⟩⟩

/--
error: could not prove that the pattern
  fun x y ↦ x / y
is well defined assuming its conditions, unsolved obligations:
x y : Foo
⊢ y.v ≠ 0
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
local declare_well_defined (x y : Foo) : x / y if []

/-! ## A condition that only delegates has to hold where everything is defined -/

def NonemptyOn (s : List Nat) (p : Nat → Prop) : Prop := s ≠ [] ∧ ∀ x, x ∈ s → p x
opaque opF (f : Nat → Nat) (s : List Nat) : Nat

/--
error: could not prove that the pattern
  fun f s ↦ opF f s
is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
s : List Nat
⊢ NonemptyOn s fun x ↦ True
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
local declare_well_defined (f : Nat → Nat) (s : List Nat) :
  opF f s if [NonemptyOn s (fun x => DefinedAt (f x))]

/-! ## `DefinedAt` cannot be proven by unfolding -/

/--
error: Tactic `unfold` failed to unfold `DefinedAt` in
  DefinedAt (f 0)
-/
#guard_msgs in
@[well_defined if [∀ x, x ≠ 0 → DefinedAt (f x)] by all_goals (intros; unfold DefinedAt; trivial)]
def atZero (f : Nat → Nat) := f 0

/-! ## A failing tactic adds no certificate

With error recovery, the error was logged, the goal admitted and the certificate added. -/

/--
error: unsolved goals
n : Nat
⊢ False
-/
#guard_msgs in
@[well_defined by · simp]
def tr1 (n : Nat) : Nat := 1 / (n - n)

/--
error: unsolved goals
n : Nat
⊢ False
---
error: the tactic proving that 'tr2' is well defined reported errors; no certificate was added
-/
#guard_msgs in
@[well_defined by exact (by simp)]
def tr2 (n : Nat) : Nat := 1 / (n - n)

/--
error: Unknown constant `Review.tr2.well_defined`
-/
#guard_msgs in
#check @tr2.well_defined

/-! ## Argument names are checked -/

/--
error: the argument name 'b' is given to two arguments of 'an1' (the other one is
  b : Nat
); if 'b' is meant as another attribute, a comma is missing
-/
#guard_msgs in
@[well_defined b if b ≠ 0] def an1 (a b : Nat) : Nat := a

theorem an2 (a : Nat) : a = a := rfl

/--
error: argument names are for the conditions of a definition, and a theorem has none (if another attribute is meant, a comma is missing)
-/
#guard_msgs in
attribute [well_defined x] an2

/-! ## The conditions are assumed in the type, from the parameters they mention on -/

-- The result type and the types of the later parameters (hypotheses too) may rely on a condition.
#guard_msgs in
@[well_defined if b ≠ 0]
def ty1 (a b : Nat) (x : Fin (a / b + 1)) (_h : a / b = 1) : Fin (a / b + 2) := ⟨x, by omega⟩

/-- info: ty1 a b x _h is well defined if
  b ≠ 0 -/
#guard_msgs in
#well_defined ty1

-- Not without the condition, and not before the parameters of the condition are there.
/--
error: could not prove that 'ty2' is well defined assuming its conditions, unsolved obligations:
a b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined]
def ty2 (a b : Nat) : Fin (a / b + 1) := 0

/--
error: could not prove that 'ty3' is well defined assuming its conditions, unsolved obligations:
a b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if b ≠ 0 ∧ c ≠ 0]
def ty3 (a b : Nat) (x : Fin (a / b + 1)) (c : Nat) : Nat := x / c

-- The same for the variables of a pattern.
def ty4 (a b : Nat) (x : Fin (a / b + 1)) : Nat := x + a / b

#guard_msgs in
declare_well_defined (a b : Nat) (x : Fin (a / b + 1)) : ty4 a b x if [b ≠ 0]

def ty5 (a b : Nat) (x : Fin (a / b + 1)) : Nat := x

/--
error: could not prove that the pattern
  fun a b x ↦ ty5 a b x
is well defined assuming its conditions, unsolved obligations:
a b : Nat
⊢ b ≠ 0

a b : Nat
x : Fin (a / b + 1)
⊢ b ≠ 0
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
declare_well_defined (a b : Nat) (x : Fin (a / b + 1)) : ty5 a b x if []

-- Through a function type alias, with named arguments.
abbrev Ty6 := Nat → Nat → Nat

#guard_msgs in
@[well_defined a b if b ≠ 0] def ty6 : Ty6 := fun a b => a / b

/-- info: Review.ty6.well_defined (a b : Nat) (h_wd : b ≠ 0) : b ≠ 0 -/
#guard_msgs in
#check ty6.well_defined

-- A function parameter with a constrained domain may only be applied in a type where its
-- conditions say so.
/--
error: could not prove that 'ty7' is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
h_wd : ∀ (x : Nat), x ≠ 0 → DefinedAt (f x)
⊢ DefinedAt (f 0)
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if ∀ x, x ≠ 0 → DefinedAt (f x)]
def ty7 (f : Nat → Nat) (_h : f 0 = 1) : Nat := f 1

#guard_msgs in
@[well_defined if ∀ x, x ≠ 0 → DefinedAt (f x)]
def ty8 (f : Nat → Nat) (_h : f 1 = 1) : Nat := f 1

end Review
