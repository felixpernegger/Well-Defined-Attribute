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

-- Not flagged: silenced, instances, proofs.
set_option linter.wellDefined.untagged false in
def l11 (n : Nat) : Nat := 10 / n
instance : HMod Bool Nat Nat := ⟨fun _ n => 10 / n⟩
theorem l12 (n : Nat) : 10 / n ≤ 10 := Nat.div_le_self _ _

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
-/
#guard_msgs in
run_cmd lintUntaggedNow

set_option linter.wellDefined.untagged false
