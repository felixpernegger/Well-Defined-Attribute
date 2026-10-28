import WellDefined

/-! Tests for the linter `linter.wellDefined.untagged`: an untagged definition (always well
defined) that directly uses operations with conditions not following from its hypotheses and
guards. The linter checks at the end of the file; here it is run early, on a synthetic
end-of-input command, and switched off at the end so that the warnings are not repeated. -/

set_option linter.unusedVariables false

open WellDefined Lean

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

-- Flagged: `x - y` needs `y ≤ x`.
def l1 (x y : Nat) : Nat := x - y

-- Not flagged: the conditions follow from a hypothesis or a guard.
def l2 (a b : Nat) (h : b ≠ 0) : Nat := a / b
def l3 (a b : Nat) : Nat := if b = 0 then 0 else a / b

-- Not flagged: tagged, at the definition or later in the file.
@[well_defined if y ≤ x]
def l4 (x y : Nat) : Nat := x - y
def l5 (n : Nat) : Nat := 10 / n
attribute [well_defined if n ≠ 0] l5
def l6 (n : Nat) : Nat := 10 / n
declare_well_defined (n : Nat) : l6 n if n ≠ 0

-- Not transitive: `l7` only uses the untagged `l1` (flagged itself), which is always well defined.
def l7 (n : Nat) : Nat := l1 n 1

-- Flagged: uses of tagged definitions have to establish their conditions.
def l8 (x y : Nat) : Nat := l4 x y

-- Flagged: the types of the parameters are checked too; so are auxiliary definitions.
def l9 (n : Nat) (i : Fin (10 / n)) : Nat := i
def l10 (n : Nat) : Nat := go n
where go (m : Nat) : Nat := 10 / m

-- Not flagged: silenced, instances, proofs.
set_option linter.wellDefined.untagged false in
def l11 (n : Nat) : Nat := 10 / n
instance : HMod Bool Nat Nat := ⟨fun _ n => 10 / n⟩
theorem l12 (n : Nat) : 10 / n ≤ 10 := Nat.div_le_self _ _

/--
warning: 'l1' has no tag, so it is always well defined, but l1 x y needs
  y ≤ x
Tag it with `@[well_defined if …]`, or with `@[well_defined]` to check that it is always well defined.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l8' has no tag, so it is always well defined, but l8 x y needs
  y ≤ x
Tag it with `@[well_defined if …]`, or with `@[well_defined]` to check that it is always well defined.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l9' has no tag, so it is always well defined, but l9 n i needs
  n ≠ 0
Tag it with `@[well_defined if …]`, or with `@[well_defined]` to check that it is always well defined.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
---
warning: 'l10.go' has no tag, so it is always well defined, but l10.go m needs
  m ≠ 0
Tag it with `@[well_defined if …]`, or with `@[well_defined]` to check that it is always well defined.

Note: This linter can be disabled with `set_option linter.wellDefined.untagged false`
-/
#guard_msgs in
run_cmd lintUntaggedNow

set_option linter.wellDefined.untagged false
