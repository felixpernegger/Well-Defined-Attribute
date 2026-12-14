module

public import WellDefinedTest.Module.Defs
import all WellDefinedTest.Module.Defs

/-! `import all` of `Defs.lean` also sees the conditions of its private declarations and the values
it does not expose. -/

public section

set_option linter.unusedVariables false

open WellDefinedTest.Module

/--
info: privDiv n is well defined if
  n ≠ 0
-/
#guard_msgs in
#well_defined privDiv

local declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

-- The value of `pubDiv` is visible, so a tag here is checked.
#guard_msgs in
declare_well_defined (n : Nat) : pubDiv n if [n ≠ 0]
