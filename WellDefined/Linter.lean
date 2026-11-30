module

public import WellDefined.Attribute

/-!
# The linter for untagged definitions

A definition without a tag (`@[well_defined …]` or `declare_well_defined`) is always well defined:
its uses need not establish anything. The linter `linter.wellDefined.untagged` warns about an
untagged definition that directly uses a term with a tag, with or without conditions (in its value
or the types of its parameters and result): it should be tagged itself, so that it is checked. This
is not transitive: uses of untagged definitions do not count, the linter warns about those where
they are declared. (The linter `linter.wellDefined.usesUntagged` of `WellDefined.Check` is the
other side: it warns at a checked declaration that relies on such a definition, also through other
untagged definitions.)

An instance is a definition of the operations of its class, which are used through the class
(`x / y` for `instance : Div Foo`): their conditions are declared with
`declare_well_defined (x y : Foo) : x / y if …`, which is checked against the instance. The linter
warns about an instance that uses tagged terms unless it is tagged or mentioned in a pattern (as
the instance of `x / y` is).

Since a definition may be tagged later in the file (`attribute [well_defined …] foo`,
`declare_well_defined`), the check runs at the end of the file, for the definitions that are still
untagged then; the warning is reported at the definition. Whether the linter is enabled is decided
at the definition (so `set_option linter.wellDefined.untagged false in def foo …` silences `foo`)
and at the end of the file.
-/

public meta section

namespace WellDefined

open Lean Meta Elab Command Linter

register_option linter.wellDefined.untagged : Bool := {
  defValue := true
  descr := "warn about a definition without `@[well_defined]` tag (which is therefore always well \
    defined) that directly uses terms with a tag"
}

/-- Warn (at `ref`) if the definition `decl` has no tag but directly uses terms with a tag (see the
module documentation). -/
def lintUntagged (decl : Name) (ref : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless (patternsFor env decl).isEmpty do return
  let isInst := isInstanceCore env decl
  -- An instance mentioned in a pattern: its operations have conditions (see the module
  -- documentation).
  if instanceHasPattern env decl then return
  -- A failing check (e.g. nested too deeply) is not reported by the linter.
  let uses ← try liftTermElabM (usesTagged decl) catch _ => pure false
  if uses then
    if isInst then
      logLintIf linter.wellDefined.untagged ref m!"the instance '{.ofConstName decl}' has no \
        `well_defined` tag, but parts of its definition are tagged: its operations count as \
        always well defined. Tag it with `@[well_defined]` if they are, or else declare their \
        conditions with `declare_well_defined`."
    else
      logLintIf linter.wellDefined.untagged ref m!"'{.ofConstName decl}' has no `well_defined` \
        tag, but parts of its definition are tagged. Tag it with `@[well_defined]` or \
        `@[well_defined if …]`."

/-- The definitions declared by the command `stx` that the linter checks at the end of the file
(those for which it is enabled), with `stx`. -/
def untaggedCandidates (stx : Syntax) : CommandElabM (Array (Name × Syntax)) := do
  let mut out := #[]
  unless getLinterValue linter.wellDefined.untagged (← getLinterOptions) do return out
  if (← get).messages.hasErrors then return out
  let env := (← getEnv).setExporting false
  for t in ← getInfoTrees do
    for decl in getDeclsByBody t do
      let some info := env.find? decl | continue
      unless info.isDefinition do continue
      if ← liftTermElabM (isProp info.type) then continue
      out := out.push (decl, stx)
  return out

/-- The linter `linter.wellDefined.untagged` (see the module documentation). Its state is the list
of the definitions of the file so far that it checks at the end (with the command declaring them,
for the position of the warning). -/
initialize untaggedLinter : StatefulLinter (Array (Name × Syntax)) Unit ←
  registerStatefulLinter #[] (post := fun stx prev _ _ _ => withSetOptionIn (fun stx => do
    if stx.isOfKind ``Parser.Command.eoi then
      if getLinterValue linter.wellDefined.untagged (← getLinterOptions) then
        for (decl, ref) in prev do lintUntagged decl ref
      return prev
    let new ← untaggedCandidates stx
    -- A definition elaborated again replaces its earlier entry.
    return prev.filter (fun (d, _) => !new.any (·.1 == d)) ++ new) stx)

/-- Run the end-of-file check of the linter `linter.wellDefined.untagged` now, on the definitions
so far (for tests). -/
def lintUntaggedNow : CommandElabM Unit := do
  let prev := (← prevLinterStatesTask (← get).prevLinterStates).get
  for (decl, ref) in untaggedLinter.prevState prev do lintUntagged decl ref

end WellDefined
