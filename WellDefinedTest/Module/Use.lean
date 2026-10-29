module

public import WellDefinedTest.Module.Defs
meta import WellDefined

/-! A plain import of `Defs.lean` sees the conditions of its public declarations, but not those of
its private ones, nor the values it does not expose. -/

public section

set_option linter.unusedVariables false

open Lean WellDefinedTest.Module

-- The conditions of a public declaration are visible.
/--
info: pubDiv n is well defined if
  n ≠ 0
-/
#guard_msgs in
#well_defined pubDiv

-- Those of a private one are not (its name is not even accessible).
/-- info: 0 pattern(s) of privDiv -/
#guard_msgs in
run_meta do
  let n := mkPrivateNameCore `WellDefinedTest.Module.Defs `WellDefinedTest.Module.privDiv
  logInfo m!"{(WellDefined.patternsFor (← getEnv) n).size} pattern(s) of privDiv"

-- The value of `pubDiv` is not exposed, so a tag here cannot check it.
/--
error: the value of 'pubDiv' is not visible here (its module does not expose it); add `import all WellDefinedTest.Module.Defs` to check it
-/
#guard_msgs in
declare_well_defined (n : Nat) : pubDiv n if [n ≠ 0]

-- Uses are checked against the conditions.
/--
error: could not prove that 'usePub' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations usePub` shows what is missing)
-/
#guard_msgs in
/-- Uses `pubDiv` without establishing its condition. -/
@[well_defined]
def usePub (n : Nat) : Nat := pubDiv n
