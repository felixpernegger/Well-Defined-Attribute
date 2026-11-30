module

public import WellDefined

/-! Tests for the linter `linter.wellDefined.untagged`: an untagged definition (always well
defined) that directly uses terms with a tag, with or without conditions. The linter checks at the
end of the file; here the check is run early (`lintUntaggedNow`), and the linter is switched off at
the end so that the warnings are not repeated. -/

@[expose] public section

set_option linter.unusedVariables false

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

@[well_defined]
def total (n : Nat) : Nat := n

-- Flagged: `x - y` is tagged, also where its conditions hold, or where the tag has no conditions.
def l1 (x y : Nat) : Nat := x - y
def l2 (a b : Nat) (h : b ≠ 0) : Nat := a / b
def l3 (a b : Nat) : Nat := if b = 0 then 0 else a / b
def l7 (n : Nat) : Nat := total n

-- Not flagged: tagged, at the definition or later in the file.
@[well_defined if y ≤ x]
def l4 (x y : Nat) : Nat := x - y
def l5 (n : Nat) : Nat := 10 / n
attribute [well_defined if n ≠ 0] l5
def l6 (n : Nat) : Nat := 10 / n
declare_well_defined (n : Nat) : l6 n if n ≠ 0

-- Not transitive: `l13` only uses the untagged `l1` (flagged itself).
def l13 (n : Nat) : Nat := l1 n 1

-- Flagged: uses of tagged definitions, the types of the parameters, auxiliary definitions.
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
warning: 'l1' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l2' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l3' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l7' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l8' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l9' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l10.go' has no `well_defined` tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or `@[well_defined if …]`.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: the instance 'instHModBoolNat_wellDefinedTest' has no `well_defined` tag, but parts of its definition are tagged: its operations count as always well defined. Tag it with `@[well_defined]` if they are, or else declare their conditions with `declare_well_defined`.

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
