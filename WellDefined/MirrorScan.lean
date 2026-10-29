module

public import WellDefined.MirrorDump

/-!
# The scan of `mirror.py`

`scripts/mirror.py scan` runs `scripts/MirrorScan.lean` (imports Mathlib), which calls
`scanMain` with the environment variable `WD_SCAN_OUT` (the output file). It writes a JSON object
with `decls`: for each declaration of Mathlib that would be in the review checklist of its mirror
(`MirrorDump.checklistKind?`, without instances),
* `name`, `module`;
* `result`: `sort` if it returns a type or a proposition (e.g. `Nat.Prime`), else `data`;
* `uses`: the number of theorems of Mathlib whose statement mentions it;
* `junk`, `njunk`: some (all: the number of) *junk lemmas* about it, see `junkLemmaHead?`;
* `signals`: `MirrorDump.signals`;
* `doc`: the start of its docstring.

`mirror.py plan` ranks the modules of Mathlib from it (and from the statements of
formal-conjectures, `scripts/StatementUsage.lean`) for tagging.
-/

public meta section

namespace WellDefined.MirrorScan

open Lean Meta Elab Command

-- `Bot`, `Top`, `Infinite` and `IsEmpty` are declared in Mathlib, which this library does not
-- import: their names are written with a single backtick.

/-- The binder types and the conclusion of `t`, syntactically (the conclusion keeps loose bound
variables). -/
partial def telescope (t : Expr) (acc : Array Expr := #[]) : Array Expr × Expr :=
  match t with
  | .forallE _ d b _ => telescope b (acc.push d)
  | .mdata _ b => telescope b acc
  | _ => (acc, t)

/-- Whether `e` is `0` or `⊥`. -/
def isZeroLit (e : Expr) : Bool :=
  (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).rawNatLit? == some 0) ||
    e.isAppOf ``Zero.zero || e.isAppOf `Bot.bot

/-- Whether `e` looks like a junk value: closed, or a constant (`0`, `1`, `⊥`, `⊤`, `∅`,
`default`, `[]`, `none`, …) of a type depending on the variables. -/
def isJunkValue (e : Expr) : Bool :=
  let e := e.consumeMData
  !e.hasLooseBVars ||
  [``OfNat.ofNat, ``Zero.zero, ``One.one, `Bot.bot, `Top.top, ``EmptyCollection.emptyCollection,
    ``Inhabited.default, ``List.nil, ``Option.none].any e.isAppOf ||
  (e.isAppOfArity ``Neg.neg 3 && !(e.getArg! 2).hasLooseBVars)

/-- Whether the hypothesis `d` puts the arguments outside of a domain: `¬p`, `x ≤ 0`, `x < 0`,
`Infinite α` or `IsEmpty α`. -/
def isEdgeHyp (d : Expr) : Bool :=
  let d := d.consumeMData
  d.isAppOf ``Not || (d.isArrow && d.bindingBody!.isConstOf ``False) ||
  ((d.isAppOfArity ``LE.le 4 || d.isAppOfArity ``LT.lt 4) && isZeroLit (d.getArg! 3)) ||
  d.isAppOf `Infinite || d.isAppOf `IsEmpty

/-- The head `f` of a *junk lemma* `h : ¬p → f x = c` (see `isEdgeHyp` and `isJunkValue`), the
Mathlib idiom recording a junk value, e.g. `integral_undef`, `orderOf_eq_zero`. Some hits are
harmless (`Finset.Icc_eq_empty`): they rank declarations for review, they do not decide it. -/
def junkLemmaHead? (type : Expr) : Option Name := do
  let (hyps, concl) := telescope type
  let concl := concl.consumeMData
  guard <| concl.isAppOfArity ``Eq 3 && isJunkValue (concl.getArg! 2) && hyps.any isEdgeHyp
  (concl.getArg! 1).getAppFn.constName?

/-- The number of characters of a docstring kept in the scan. -/
def docLength : Nat := 400

/-- Write the scan described in the module docstring. -/
def scanMain : MetaM Unit := do
  let env ← getEnv
  let some outFile ← IO.getEnv "WD_SCAN_OUT" | throwError "WD_SCAN_OUT is not set"
  let modOf (n : Name) : Name :=
    ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
  let mut uses : Std.HashMap Name Nat := {}
  let mut junk : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.map₁.toList do
    unless ci matches .thmInfo _ do continue
    if (modOf n).getRoot != `Mathlib || n.isInternalDetail then continue
    for c in ci.type.getUsedConstants do uses := uses.insert c (uses.getD c 0 + 1)
    if let some f := junkLemmaHead? ci.type then
      junk := junk.insert f ((junk.getD f #[]).push n)
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    -- `checklistKind?` only keeps definitions; skip the rest before its `isProp`.
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    let mod := modOf n
    unless mod.getRoot == `Mathlib do continue
    let some kind ← (try MirrorDump.checklistKind? n catch _ => pure none) | continue
    if kind == "instance" then continue
    let result ← forallTelescopeReducing ci.type fun _ t => do
      return if (← whnfD t).isSort then "sort" else "data"
    let sigs ← try MirrorDump.signals n catch _ => pure #[]
    let doc := (← findDocString? env n).map fun d => String.ofList (d.toList.take docLength)
    let js := junk.getD n #[]
    out := out.push <| Json.mkObj [("name", toJson n), ("module", toJson mod), ("result", result),
      ("uses", uses.getD n 0), ("junk", toJson (js.extract 0 6)), ("njunk", js.size),
      ("signals", toJson sigs), ("doc", toJson doc)]
  IO.FS.writeFile outFile (Json.mkObj [("decls", Json.arr out)]).compress

end WellDefined.MirrorScan
