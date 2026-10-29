module

public import WellDefined

/-! Tags in the module system, used by `Use.lean` and `UseAll.lean`: the conditions of a
declaration live in its scope. The definitions are public but not exposed (no `@[expose]`). -/

public section

set_option linter.unusedVariables false

namespace WellDefinedTest.Module

local declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

/-- Junk at `0`. -/
@[well_defined if [n ≠ 0]]
def pubDiv (n : Nat) : Nat := 10 / n

-- The value of a definition that is not exposed is checked in its module.
/--
error: could not prove that 'uncovered' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations uncovered` shows what is missing)
-/
#guard_msgs in
/-- Junk at `0`, but not tagged so. -/
@[well_defined]
def uncovered (n : Nat) : Nat := 10 / n

/-- Junk at `0`, private: its conditions are only visible with `import all`. -/
@[well_defined if [n ≠ 0]]
private def privDiv (n : Nat) : Nat := 10 / n

/-- A private condition. -/
private def Secret (n : Nat) : Prop := n ≠ 0

/-- Junk at `0`, with the private condition `Secret`. -/
def secretDiv (n : Nat) : Nat := n

-- The conditions of a public declaration may not mention private ones (unless they are `local`).
/--
error: the pattern
  fun n ↦ secretDiv n
of the public 'secretDiv' or its conditions mention 'Secret', which is not public; make it public or the conditions `local`
-/
#guard_msgs in
declare_well_defined (n : Nat) : secretDiv n if [Secret n]

#guard_msgs in
local declare_well_defined (n : Nat) : secretDiv n if [Secret n]

end WellDefinedTest.Module
