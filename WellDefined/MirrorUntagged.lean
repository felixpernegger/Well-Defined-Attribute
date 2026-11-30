module

public import WellDefined.MirrorDump
public import WellDefined.Check

/-!
# The untagged definitions of the mirrored libraries that use terms with conditions

A definition without a tag counts as always well defined. The linter `linter.wellDefined.untagged`
(`WellDefined.Linter`) warns about an untagged definition that directly uses a term whose tag has
conditions, so that only those need a tag; but it only runs in the files that are compiled with it.
`scripts/mirror.py untagged` reports the same for the definitions of the mirrored libraries
(Mathlib, core, the vendored ones), given the tags of the mirror: it runs
`scripts/MirrorUntagged.lean` (everything, imports Mathlib) or `scripts/MirrorUntaggedCore.lean`
(only core and its mirror), which call `untaggedMain` with the environment variables
`WD_UNTAGGED_OUT` (the output file) and `WD_UNTAGGED_PREFIXES` (module names separated by spaces:
only the modules below one of them are looked at; all, if empty).

The output has one line of JSON for each module with such definitions (written as it is found, so
that an interrupted run keeps what it has): `module` and `decls`, each with
* `name`, `kind` (`def`, `instance`);
* `terms`: the terms with conditions it uses (see `WellDefined.untaggedUses`), at most `maxTerms`;
* `nterms`: their number;
* `heads`: the constants at the head of these terms;
* `error`: instead of the last three, if collecting failed (e.g. out of heartbeats).

A last line has `done` (the number of definitions looked at).

Where this report is empty, "untagged, hence always well defined" is justified relative to the
tags: every untagged definition only uses terms without conditions. It does not see a junk value
that is not written with a term with conditions (`if x = 0 then 0 else …`, an operation that
should have a tag and has none); those are found by review (`mirror.py triage`).
-/

public meta section

namespace WellDefined.MirrorUntagged

open Lean Meta Elab Command

/-- The number of terms kept for each definition. -/
def maxTerms : Nat := 5

/-- The heartbeats (in thousands) for collecting one definition. -/
def heartbeatsPerDecl : Nat := 400000

/-- The kind of `c` (`def` or `instance`) if the report looks at it: what the linter
`linter.wellDefined.untagged` looks at in a file, i.e. a definition written in the source (also a
private one or a `where` helper) that is not a proof; and, as in the review checklist
(`MirrorDump.checklistKind?`), not a projection, a metaprogram or an instance of a class in
`MirrorDump.boringClasses`. -/
def kind? (c : Name) : MetaM (Option String) := do
  let env ← getEnv
  if (privateToUserName c).isInternalDetail || isAuxRecursor env c || isNoConfusion env c ||
      isMatcherCore env c || (← isProjectionFn c) then
    return none
  let info ← getConstInfo c
  unless info matches .defnInfo _ | .opaqueInfo _ do return none
  -- Generated declarations (`noConfusionType`, `ctorIdx`, …) have no source range.
  if (← findDeclarationRanges? c).isNone then return none
  if isStructure env c.getPrefix &&
      (getStructureParentInfo env c.getPrefix).any (·.projFn == c) then
    return none
  if ← isProp info.type then return none
  -- Metaprograms (parsers, elaborators, tactics); `Init.Prelude` declares much of `Lean`.
  let user := privateToUserName c
  if user.getRoot == `Mathlib || user.getRoot == `Lean ||
      info.type.getUsedConstants.any (·.getRoot == `Lean) then
    return none
  if isInstanceCore env c then
    let cls ← forallTelescopeReducing info.type fun _ t => return t.getAppFn.constName?
    if cls.any MirrorDump.boringClasses.contains then return none
    return some "instance"
  return some "def"

/-- The entry of the definition `c` of kind `kind` in the report, if it has no tag but uses terms
with conditions (or collecting them fails). Run with fresh caches and its own heartbeats. -/
def entry? (c : Name) (kind : String) : MetaM (Option Json) := do
  let base := [("name", toJson c), ("kind", toJson kind)]
  let act : MetaM (Option Json) := do
    let uses ← untaggedUses c
    if uses.isEmpty then return none
    let terms ← (uses.extract 0 maxTerms).mapM fun (_, msg) => return (← msg.format).pretty 100
    let heads := uses.filterMap (·.1.getAppFn.constName?) |>.foldl (init := #[]) fun acc h =>
      if acc.contains h then acc else acc.push h
    return some <| Json.mkObj <|
      base ++ [("terms", toJson terms), ("nterms", uses.size), ("heads", toJson heads)]
  let limited : MetaM (Option Json) :=
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := heartbeatsPerDecl * 1000 }) <|
      withCurrHeartbeats act
  -- Fresh caches for each definition, so that memory stays bounded over a whole library.
  let fresh : MetaM (Option Json) := liftM (m := CoreM) (limited.run' {} {})
  tryCatchRuntimeEx fresh fun ex => do
    let msg ← ex.toMessageData.toString
    return some <| Json.mkObj (base ++ [("error", toJson (msg.take 300).toString)])

/-- Write the report described in the module docstring. -/
def untaggedMain : MetaM Unit := do
  let env ← getEnv
  let some outFile ← IO.getEnv "WD_UNTAGGED_OUT" | throwError "WD_UNTAGGED_OUT is not set"
  let prefixes := ((← IO.getEnv "WD_UNTAGGED_PREFIXES").getD "").splitOn " " |>.filter (· ≠ "")
  let h ← IO.FS.Handle.mk outFile .write
  let mut looked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mirroredRoots.contains mod.getRoot do continue
    -- Module names are compared without `«»`, as `mirror.py` writes them.
    let name := mod.toString (escape := false)
    unless prefixes.isEmpty || prefixes.any (fun p => name == p || name.startsWith (p ++ ".")) do
      continue
    let mut decls := #[]
    for c in data.constNames do
      let some kind ← (try kind? c catch _ => pure none) | continue
      looked := looked + 1
      if let some e ← entry? c kind then decls := decls.push e
    unless decls.isEmpty do
      h.putStrLn (Json.mkObj [("module", name), ("decls", Json.arr decls)]).compress
      h.flush
  h.putStrLn (Json.mkObj [("done", toJson looked)]).compress
  h.flush

end WellDefined.MirrorUntagged
