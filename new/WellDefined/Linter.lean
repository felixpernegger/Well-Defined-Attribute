import WellDefined.Attribute

/-!
# The linter for untagged definitions

A definition without a tag (`@[well_defined …]` or `declare_well_defined`) is always well defined:
its uses need not establish anything. The linter `linter.wellDefined.untagged` warns about an
untagged definition whose own definition is not obviously well defined everywhere: it directly
uses an operation with well-definedness conditions (in its value or the types of its parameters
and result), and the conditions do not follow directly from its hypotheses and guards (see
`withDisplayedObligations`). This is not transitive: untagged definitions it uses count as always
well defined, and the linter warns about them where they are declared.

Since a definition may be tagged later in the file (`attribute [well_defined …] foo`,
`declare_well_defined`), the check runs at the end of the file, for the definitions that are still
untagged then; the warning is reported at the definition. Whether the linter is enabled is decided
at the definition (so `set_option linter.wellDefined.untagged false in def foo …` silences `foo`)
and at the end of the file.
-/

namespace WellDefined

open Lean Meta Elab Command Linter

register_option linter.wellDefined.untagged : Bool := {
  defValue := true
  descr := "warn about a definition without `@[well_defined]` tag (which is therefore always well \
    defined) that directly uses operations with well-definedness conditions"
}

/-- Warn (at `ref`) if the definition `decl` has no tag but needs conditions (see the module
documentation). -/
def lintUntagged (decl : Name) (ref : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let some info := env.find? decl | return
  unless (patternsFor env decl).isEmpty do return
  liftTermElabM do
    let us := info.levelParams.map mkLevelParam
    -- A failing check (e.g. nested too deeply) is not reported by the linter.
    try
      withDisplayedObligations decl us #[] fun head _ _ rest => do
        unless rest.isEmpty do
          logLintIf linter.wellDefined.untagged ref m!"'{.ofConstName decl}' has no tag, so it is \
            always well defined, but {head} needs{exprLines rest}\nTag it with \
            `@[well_defined if …]`, or with `@[well_defined]` to check that it is always well \
            defined."
    catch _ => pure ()

/-- The definitions declared by the command `stx` that the linter checks at the end of the file
(those for which it is enabled), with `stx`. -/
def untaggedCandidates (stx : Syntax) : CommandElabM (Array (Name × Syntax)) := do
  let mut out := #[]
  unless getLinterValue linter.wellDefined.untagged (← getLinterOptions) do return out
  if (← get).messages.hasErrors then return out
  let env ← getEnv
  for t in ← getInfoTrees do
    for decl in getDeclsByBody t do
      let some info := env.find? decl | continue
      unless info.isDefinition && !isInstanceCore env decl do continue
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
