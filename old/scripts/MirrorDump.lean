import Mathlib
import FormalConjecturesForMathlib
import WellDefinedMathlib

/-!
# Dump for `mirror.py`

Run by `old/scripts/mirror.py` as `lake env lean old/scripts/MirrorDump.lean`, with the
environment variables `WD_MIRROR_MODULES` (the mirrored modules whose declarations are listed,
separated by spaces) and `WD_MIRROR_OUT` (the output file). Writes a JSON object with
* `modules`: every imported module with its direct imports,
* `decls`: for each requested module, the declarations of the review checklist of its mirror,
* `mirror`: for each module of `WellDefinedMathlib`, its tags with their heads and homes.
-/

open Lean Meta Elab Command WellDefined

set_option pp.unicode.fun true
-- The whole dump is one command, so its heartbeats grow with the mirror.
set_option maxHeartbeats 0

/-- Classes whose instances never carry junk values; they are left out of the checklist. -/
def boringClasses : List Name :=
  [``Repr, ``ToString, ``Std.ToFormat, ``Hashable, ``Decidable, ``Inhabited, ``Nonempty]

/-- The kind of `c` if it belongs in the review checklist (`def`, `abbrev`, `opaque` or
`instance`): written in the source, not a proof, a projection, a metaprogram or an instance of a
class in `boringClasses`. -/
def checklistKind? (c : Name) : MetaM (Option String) := do
  let env ← getEnv
  if isPrivateName c || c.isInternalDetail || isAuxRecursor env c || isNoConfusion env c ||
      isMatcherCore env c || (← isProjectionFn c) then
    return none
  -- Generated declarations (`noConfusionType`, `ctorIdx`, …) have no source range.
  if (← findDeclarationRanges? c).isNone then return none
  -- Projections to parent classes.
  if isStructure env c.getPrefix &&
      (getStructureParentInfo env c.getPrefix).any (·.projFn == c) then
    return none
  let info ← getConstInfo c
  let kind ← match info with
    | .defnInfo d => pure (if d.hints matches .abbrev then "abbrev" else "def")
    | .opaqueInfo _ => pure "opaque"
    | _ => return none
  if ← isProp info.type then return none
  -- Metaprograms (parsers, elaborators, tactics).
  if c.getRoot == `Mathlib || info.type.getUsedConstants.any (·.getRoot == `Lean) then
    return none
  if isInstanceCore env c then
    let cls ← forallTelescopeReducing info.type fun _ t => return t.getAppFn.constName?
    if cls.any boringClasses.contains then return none
    return some "instance"
  return some kind

/-- The checklist entries of the module `mod`, in source order. -/
def checklist (mod : Name) : MetaM (Array Json) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | return #[]
  let mut out := #[]
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some kind ← checklistKind? c | continue
    let sig := (← PrettyPrinter.ppSignature c).fmt.pretty 86
    let doc ← findDocString? env c
    let line := (← findDeclarationRanges? c).map (·.range.pos.line) |>.getD 0
    out := out.push <| Json.mkObj [("name", toJson c), ("kind", kind), ("signature", sig),
      ("doc", toJson doc), ("line", line)]
  return out.qsort fun a b => (a.getObjValAs? Nat "line").toOption.getD 0 <
    (b.getObjValAs? Nat "line").toOption.getD 0

/-- A tag of a mirror module: its head, its pattern (as text), the constants of its pattern (the
declarations it reviews, e.g. `ArithmeticFunction.sigma` besides the head `DFunLike.coe`),
whether it has no conditions, and its homes. -/
def tagJson (head : Name) (pattern : Expr) (total : Bool) (consts : Array Name) :
    MetaM Json := do
  let (p, mentions) ← lambdaTelescope pattern fun _ b =>
    return (toString (← ppExpr b), b.getUsedConstants)
  return Json.mkObj [("head", toJson head), ("pattern", p), ("mentions", toJson mentions),
    ("total", total), ("homes", toJson (homeModules (← getEnv) consts))]

/-- The tags of each module of the mirror. -/
def mirrorTags : MetaM Json := do
  let env ← getEnv
  let mut out := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless mirrorRoot.isPrefixOf mod do continue
    let mut tags := #[]
    for e in wellDefinedPatternExt.ext.getModuleEntries env i do
      let e := match e with | .global e => e | .scoped _ e => e
      tags := tags.push (← tagJson e.head e.pattern e.conds.isEmpty e.constants)
    for e in wellDefinedIffExt.getModuleEntries env i do
      let consts := ((env.find? e.lemma).map (·.type.getUsedConstants)).getD #[]
      tags := tags.push (← tagJson e.entry.head e.entry.pattern e.newConds.isEmpty consts)
    out := out.push (mod.toString, Json.arr tags)
  return Json.mkObj out.toList

run_meta do
  let env ← getEnv
  let some outFile ← IO.getEnv "WD_MIRROR_OUT" | throwError "WD_MIRROR_OUT is not set"
  let requested := ((← IO.getEnv "WD_MIRROR_MODULES").getD "").splitOn " " |>.filter (· ≠ "")
  let modules := (env.header.moduleNames.zip env.header.moduleData).map fun (n, d) =>
    (n.toString, toJson (d.imports.map (·.module)))
  let mut decls := #[]
  for m in requested do
    -- `m` is written without `«»`, e.g. `FormalConjecturesForMathlib.Geometry.2d`.
    let some mod := env.header.moduleNames.find? (·.toString (escape := false) == m)
      | throwError "unknown module {m}"
    decls := decls.push (m, Json.arr (← checklist mod))
  let json := Json.mkObj [("modules", Json.mkObj modules.toList),
    ("decls", Json.mkObj decls.toList), ("mirror", ← mirrorTags)]
  IO.FS.writeFile outFile json.compress
