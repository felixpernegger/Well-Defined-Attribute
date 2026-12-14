module

public import WellDefined

/-! Tests for the linter `linter.wellDefined.untagged`: an untagged definition (always well
defined) that directly uses terms whose tag has conditions. The linter checks at the end of the
file; here the check is run early (`lintUntaggedNow`), and the linter is switched off at the end so
that the warnings are not repeated. -/

@[expose] public section

set_option linter.unusedVariables false

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

@[well_defined]
def total (n : Nat) : Nat := n

-- Flagged: the tag of `x - y` has conditions, also where they hold.
def l1 (x y : Nat) : Nat := x - y
def l2 (a b : Nat) (h : b ≠ 0) : Nat := a / b
def l3 (a b : Nat) : Nat := if b = 0 then 0 else a / b
def l14 : Nat := 1 / 1

-- Not flagged: nothing with conditions. A tag without conditions is always well defined (it is
-- checked), so its uses need no tag: only definitions that use terms with conditions do.
def l7 (n : Nat) : Nat := total n
def l15 : Nat := 1
@[well_defined]
def l16 : Nat := 1 / 1
def l17 : Nat := l16 + l7 l15

-- Not flagged: tagged, at the definition or later in the file.
@[well_defined if y ≤ x]
def l4 (x y : Nat) : Nat := x - y
def l5 (n : Nat) : Nat := 10 / n
attribute [well_defined if n ≠ 0] l5
def l6 (n : Nat) : Nat := 10 / n
declare_well_defined (n : Nat) : l6 n if n ≠ 0

-- Not transitive: `l13` only uses the untagged `l1` (flagged itself).
def l13 (n : Nat) : Nat := l1 n 1

-- Flagged: uses of definitions with conditions, the types of the parameters, auxiliary definitions.
def l8 (x y : Nat) : Nat := l4 x y
def l9 (n : Nat) (i : Fin (10 / n)) : Nat := i
def l10 (n : Nat) : Nat := go n
where go (m : Nat) : Nat := 10 / m

-- Flagged: an instance, whose operations count as always well defined.
instance : HMod Bool Nat Nat := ⟨fun _ n => 10 / n⟩

-- Not flagged: silenced, proofs, an instance whose operation has conditions.
set_option linter.wellDefined.untagged false in
def l11 (n : Nat) : Nat := 10 / n
theorem l12 (n : Nat) : 10 / n ≤ 10 := Nat.div_le_self _ _
instance : HPow Bool Nat Nat := ⟨fun _ n => 10 / n⟩
declare_well_defined (b : Bool) (n : Nat) : b ^ n if [n ≠ 0]

/--
warning: 'l1' has no `well_defined` tag, but its definition uses terms that have conditions:
  x - y
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l2' has no `well_defined` tag, but its definition uses terms that have conditions:
  a / b
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l3' has no `well_defined` tag, but its definition uses terms that have conditions:
  a / b
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l14' has no `well_defined` tag, but its definition uses terms that have conditions:
  1 / 1
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l8' has no `well_defined` tag, but its definition uses terms that have conditions:
  l4 x y
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l9' has no `well_defined` tag, but its definition uses terms that have conditions:
  10 / n
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l10.go' has no `well_defined` tag, but its definition uses terms that have conditions:
  10 / m
Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: the instance 'instHModBoolNat_wellDefinedTest' has no `well_defined` tag, but its definition uses terms that have conditions:
  10 / n
Its operations count as always well defined. Tag it with `@[well_defined]` if they are, or else declare their conditions with `declare_well_defined`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
-/
#guard_msgs in
run_cmd lintUntaggedNow

set_option linter.wellDefined.untagged false

/-! ## Operations of a class at a variable instance

The check of a definition does not cover its instances: `a / b` has no conditions for `[Div α]`,
but it has for `α := Nat`. -/

/--
warning: 'gen1' uses
  a / b
at an instance that is a variable, to which no pattern applies, while there are patterns for other instances: the check does not cover the instances of 'gen1' at which these operations have conditions. Tag the operation for the class, or restrict the definition.

Note: This linter can be disabled with `set_option linter.wellDefined.genericInstance false`
-/
#guard_msgs in
@[well_defined] def gen1 {α : Type} [Div α] (a b : α) : α := a / b

-- Not flagged: a theorem (it is not instantiated by a use), an operation without any pattern.
#guard_msgs in
@[well_defined] theorem gen2 {α : Type} [Div α] (a b : α) : a / b = a / b := rfl

#guard_msgs in
@[well_defined] def gen3 {α : Type} [Mul α] (a b : α) : α := a * b

/-! ## Patterns without a value to check -/

set_option linter.wellDefined.trusted true

/--
warning: the pattern
  fun {α} [Div α] a b ↦ a / b
has no value to check (its head is an operation of a class at an instance that cannot be unfolded, a structure projection or an axiom): its conditions are trusted. Mark it `trusted`.

Note: This linter can be disabled with `set_option linter.wellDefined.trusted false`
-/
#guard_msgs in
local declare_well_defined {α : Type} [Div α] (a b : α) : a / b if []

axiom ax1 : Nat → Nat

/--
warning: the pattern
  fun n ↦ ax1 n
has no value to check (its head is an operation of a class at an instance that cannot be unfolded, a structure projection or an axiom): its conditions are trusted. Mark it `trusted`.

Note: This linter can be disabled with `set_option linter.wellDefined.trusted false`
-/
#guard_msgs in
local declare_well_defined (n : Nat) : ax1 n if [n ≠ 0]

-- Not flagged: the attribute on a declaration without a value states its conditions.
#guard_msgs in
@[well_defined if n ≠ 0] axiom ax2 (n : Nat) : Nat

/-! ## Overriding conditions that are already declared

The linter `linter.wellDefined.override`: a more specific pattern replaces the conditions of the
more general one where it matches. -/

set_option linter.wellDefined.trusted false

def Hard (x : Nat) : Prop := x < 5

@[well_defined if Hard x by all_goals (unfold Hard at h_wd; omega)]
def ov (x : Nat) : Nat := 10 / (5 - x)

-- A specialization.
/--
warning: the pattern
  ov 1
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  Hard 1
which they needed by the pattern
  fun x ↦ ov x

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
declare_well_defined : ov 1 if []

-- Not flagged: the condition is stated again; the linter is switched off.
#guard_msgs in
declare_well_defined : ov 2 if Hard 2

#guard_msgs in
set_option linter.wellDefined.override false in
declare_well_defined : ov 3 if []

/-- A class with a division. -/
class Dv (α : Type) where
  /-- The division. -/
  dv : α → α → α

instance : Dv Nat := ⟨fun a b => a / b⟩
instance : Dv Int := ⟨fun a _ => a⟩

declare_well_defined trusted {α : Type} [Dv α] [OfNat α 0] (a b : α) : Dv.dv a b if b ≠ 0

-- A concrete type for a pattern of a class.
/--
warning: the pattern
  fun a b ↦ Dv.dv a b
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  b ≠ 0
which they needed by the pattern
  fun {α} [Dv α] [OfNat α 0] a b ↦ Dv.dv a b

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
declare_well_defined (a b : Int) : Dv.dv a b if []

-- Not flagged: more conditions (the same condition, with the instance of the type).
#guard_msgs in
declare_well_defined trusted (a b : Nat) : Dv.dv a b if [b ≠ 0, a ≠ 0]

-- A tag of notation whose instance is a tagged function.
structure W where
  /-- The value. -/
  v : Nat

@[well_defined if b.v ≠ 0]
def W.quot (a b : W) : W := ⟨a.v / b.v⟩

instance : Mod W := ⟨W.quot⟩

/--
warning: the pattern
  fun a b ↦ a % b
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  b.v ≠ 0
which they needed by the pattern
  fun a b ↦ a.quot b

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
declare_well_defined trusted (a b : W) : a % b if []

-- The other order: the general pattern comes after the specialization.
def late (x y : Nat) : Nat := x / y

declare_well_defined (x : Nat) : late x 2 if []

/--
warning: the conditions of the pattern
  fun x y ↦ late x y
are overridden by a more specific pattern that is already declared: the terms matching
  fun x ↦ late x 2
do not need
  2 ≠ 0

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
declare_well_defined (x y : Nat) : late x y if y ≠ 0

-- The same for the attribute.
def late' (x : Nat) : Nat := 10 / x

declare_well_defined trusted : late' 1 if []

/--
warning: the conditions of the pattern
  fun x ↦ late' x
are overridden by a more specific pattern that is already declared: the terms matching
  late' 1
do not need
  1 ≠ 0

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
attribute [well_defined if x ≠ 0] late'

-- Not flagged: the same pattern again (it has its own warning, the conditions are combined), and
-- patterns for another number of arguments (both apply).
def tbl (n : Nat) : Nat → Nat := fun k => k / (n + 1)

declare_well_defined (n : Nat) : tbl n if n ≠ 0

#guard_msgs in
declare_well_defined (n k : Nat) : tbl n k if k < 10

/-! ## Checked declarations relying on untagged definitions

The linter `linter.wellDefined.usesUntagged`: an untagged definition counts as always well defined,
so a check passes over it. A checked declaration is told which untagged definitions of the project
it relies on whose definitions use terms that have conditions. -/

def uu (n : Nat) : Nat := 10 / n

/--
warning: 'uu1' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  uu
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
def uu1 (n : Nat) : Nat := uu n

-- Through other untagged definitions; an untagged definition without such terms is not listed.
def uuVia (n : Nat) : Nat := uu n + 1
def uuClean (n : Nat) : Nat := n + 1

/--
warning: 'uu2' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  uu
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
theorem uu2 (n : Nat) : uuVia n ≤ uuClean (uuVia n) := Nat.le_succ _

-- A `where` helper, a `partial def`, an `opaque`, an instance.
partial def uuPart (n : Nat) : Nat := if n = 0 then 10 / n else uuPart (n - 1)
opaque uuOpaque (n : Nat) : Nat := 10 / n

structure UU where
  /-- The value. -/
  v : Nat

instance : Sub UU := ⟨fun a b => ⟨a.v / b.v⟩⟩

/--
warning: 'uu3' relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  instSubUU
  uuOpaque
  uuPart
  uu3.go
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
@[well_defined]
def uu3 (x y : UU) (n : Nat) : Nat := go n + uuPart n + uuOpaque n + (x - y).v
where go (m : Nat) : Nat := 10 / m

-- The value of a pattern.
def uu4 (n : Nat) : Nat := uu n

/--
warning: the pattern
  fun n ↦ uu4 n
relies on definitions without a `well_defined` tag, although their definitions use terms that have conditions:
  uu
They count as always well defined, so the check does not cover them. Tag them with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.usesUntagged false`
-/
#guard_msgs in
declare_well_defined (n : Nat) : uu4 n if []

-- `#well_defined_obligations` says so too.
/--
info: uu2 n is always well defined

Warning: uu2 n relies on definitions without a tag, although their definitions use terms that have conditions:
  uu
-/
#guard_msgs in
#well_defined_obligations uu2

-- Not flagged: the proof of a theorem is not checked; an instance whose operation has conditions;
-- the linter is switched off.
#guard_msgs in
@[well_defined]
theorem uu5 : True := by have := uu 0; trivial

instance : Mul UU := ⟨fun a b => ⟨a.v / b.v⟩⟩

declare_well_defined (x y : UU) : x * y if y.v ≠ 0

#guard_msgs in
@[well_defined if y.v ≠ 0]
def uu6 (x y : UU) : UU := x * y

#guard_msgs in
set_option linter.wellDefined.usesUntagged false in
@[well_defined]
def uu7 (n : Nat) : Nat := uu n
