module

public import WellDefined.Attribute

/-!
# The linter for untagged definitions

A definition without a tag (`@[well_defined …]` or `declare_well_defined`) is always well defined:
its uses need not establish anything. The linter `linter.wellDefined.untagged` warns about an
untagged definition that directly uses a term with conditions, i.e. a term whose tag has any
conditions (in its value or the types of its parameters and result; `1 / 1` counts, the conditions
need not fail): it should be tagged itself, so that it is checked. Terms whose tag has no
conditions do not count: `def c := a` needs no tag if `a` is tagged `@[well_defined]`. This is not
transitive either: uses of untagged definitions do not count, the linter warns about those where
they are declared. (The linter `linter.wellDefined.usesUntagged` of `WellDefined.Check` is the
other side: it warns at a checked declaration that relies on such a definition, also through other
untagged definitions.)

So only definitions that use terms with conditions need a tag, and where the linter is silent,
"untagged" is justified: an untagged definition without a warning only uses terms that are always
well defined (checked tags without conditions, and untagged definitions, justified in turn where
the linter is silent about them). What the linter cannot see is a junk value that is not written
with a term with conditions (`if x = 0 then 0 else …` in the definition itself, an operation that
should have a tag and has none). For the definitions of other libraries, which are not compiled
with the linter, `scripts/mirror.py untagged` reports the same (`WellDefined.MirrorUntagged`).

An instance is a definition of the operations of its class, which are used through the class
(`x / y` for `instance : Div Foo`): their conditions are declared with
`declare_well_defined (x y : Foo) : x / y if …`, which is checked against the instance. The linter
warns about an instance that uses terms with conditions unless it is tagged or mentioned in a
pattern (as the instance of `x / y` is).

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
    defined) that directly uses terms whose tag has conditions"
}

/-- Warn (at `ref`) if the definition `decl` has no tag but directly uses terms with conditions
(see the module documentation and `untaggedUses`). -/
def lintUntagged (decl : Name) (ref : Syntax) : CommandElabM Unit := do
  -- A failing check (e.g. nested too deeply) is not reported by the linter.
  let uses ← try liftTermElabM (untaggedUses decl) catch _ => pure #[]
  if uses.isEmpty then return
  if isInstanceCore (← getEnv) decl then
    logLintIf linter.wellDefined.untagged ref m!"the instance '{.ofConstName decl}' has no \
      `well_defined` tag, but its definition uses terms that have conditions:{usesLines uses}\n\
      Its operations count as always well defined. Tag it with `@[well_defined]` if they are, \
      or else declare their conditions with `declare_well_defined`."
  else
    logLintIf linter.wellDefined.untagged ref m!"'{.ofConstName decl}' has no `well_defined` \
      tag, but its definition uses terms that have conditions:{usesLines uses}\n\
      Tag it with `@[well_defined]` or `@[well_defined if …]`."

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
