/-! # Dump the conditions of the `for body` definitions of a benchmark file

Appended (not imported) by `old/scripts/benchmark.py dump` to a copy of a benchmark file of the old
design. `#dump_wd_conditions` prints, for every definition of the file with a predicate generated
by `@[well_defined for body]`, one line `WD_CONDS <json>`: the declaration, its binder names, and
its conditions as the old design resolves them (simplified by `well_defined_iff` if possible,
otherwise the unfolded predicate), pretty-printed for the explicit conditions
`@[well_defined if [...]]` of the new design. A generated predicate `bar.WellDefinedAt as` of
another definition is printed as `well_defined% (bar as)`, which the new design elaborates to the
explicit conditions of `bar`. Each printed condition is parsed and elaborated again and compared
with the original (`roundtrip`). -/

namespace WellDefinedDump

open Lean Meta Elab Term Command WellDefined

/-- Marker for "the conditions of `x`", printed as `well_defined% (x)`. -/
def wdOf {α : Sort _} (_x : α) : Prop := True

/-- Print `wdOf x` as `well_defined% (x)`. -/
@[app_unexpander wdOf] def unexpandWdOf : PrettyPrinter.Unexpander
  | `($_ $x) => `(well_defined% ($x))
  | _ => throw ()

/-- Replace each generated predicate `bar.WellDefinedAt as` in `e` by `wdOf (bar as)`. -/
def markPreds (env : Environment) (e : Expr) : MetaM Expr :=
  -- `pre`, so that the whole application is replaced, not its head first.
  Meta.transform e (pre := fun e => do
    let .const p us := e.getAppFn | return .continue
    unless isWellDefinedPred env p do return .continue
    let app := mkAppN (.const p.getPrefix us) e.getAppArgs
    return .done (← mkAppM ``wdOf #[app]))

/-- Whether `c` is trivially true: `True` under binders and hypotheses (`∀ x ∈ s, True`). -/
def isTrivial (c : Expr) : MetaM Bool :=
  forallTelescope c fun _ b => return b.isConstOf ``True

/-- The conjuncts of `e`. -/
partial def conjuncts (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appArg! (conjuncts e.appFn!.appArg! acc) else acc.push e

/-- The conditions of `decl` applied to `xs`: as resolved (simplified by `well_defined_iff` if
possible); a condition that is the predicate of `decl` itself is unfolded one layer. -/
def conditionsOf (decl : Name) (xs : Array Expr) (us : List Level) : MetaM (Array Expr × Bool) := do
  let app := mkAppN (.const decl us) xs
  let some r ← resolveWellDefined? app (fuel := 0) | return (#[], false)
  let env ← getEnv
  let some pred := wellDefinedPred? env decl | return (r.conds, r.simplifiedBy.isSome)
  let mut out := #[]
  for c in r.conds do
    if c.getAppFn.constName? == some pred then
      let info ← getConstInfo pred
      let v := (info.value!.instantiateLevelParams info.levelParams us).beta c.getAppArgs
      out := conjuncts v out
    else
      out := out.push c
  return (← out.filterM (fun c => return !(← isTrivial c)), r.simplifiedBy.isSome)

/-- Whether the printed condition `s` elaborates (in the current context) to something defeq to
`c`. With `elabOnly` (for conditions printed with `well_defined% (bar as)`, which old elaborates to
the possibly simplified conditions of `bar`, not to `bar.WellDefinedAt as`), only whether it
elaborates. -/
def roundtrips (s : String) (c : Expr) (elabOnly : Bool) : TermElabM Bool := do
  let env ← getEnv
  let .ok stx := Parser.runParserCategory env `term s | return false
  try
    let e ← withoutErrToSorry <| elabTerm stx (some (mkSort .zero))
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasSyntheticSorry then return false
    if elabOnly then return true
    withTransparency .default (isDefEq e c)
  catch _ => return false

/-- A JSON string literal. -/
def jsonStr (s : String) : String := (Json.str s).compress

/-- `#dump_wd_conditions` (see the module docstring). -/
elab "#dump_wd_conditions" : command => do
  let env ← getEnv
  let decls := env.constants.map₂.foldl (fun acc n _ =>
    if (wellDefinedPredEntry? env n).isSome then acc.push n else acc) #[]
  for decl in decls do
    liftTermElabM do
      let info ← getConstInfo decl
      let us := info.levelParams.map mkLevelParam
      forallTelescope (← unfoldArrowAliases info.type) fun xs _ => do
        -- Name inaccessible binders (pattern-matching definitions), so that conditions can refer
        -- to them; the new attribute renames explicit arguments with `@[well_defined x₁ … if …]`.
        let mut lctx ← getLCtx
        let mut names := #[]
        let mut renamed := false
        for x in xs, i in [0:xs.size] do
          let n := (lctx.getFVar! x).userName
          if (n.hasMacroScopes || n.isAnonymous) && (← x.fvarId!.getBinderInfo).isExplicit then
            let n' := Name.mkSimple s!"x{i}"
            lctx := lctx.setUserName x.fvarId! n'
            names := names.push (n', (← x.fvarId!.getBinderInfo).isExplicit)
            renamed := true
          else
            names := names.push (n, (← x.fvarId!.getBinderInfo).isExplicit)
        withLCtx lctx (← getLocalInstances) do
          let (conds, simplified) ← conditionsOf decl xs us
          -- A closed condition (mentioning none of the arguments) is not a condition of the
          -- definition: the new design proves it once, when checking the definition.
          let conds := conds.filter fun c => xs.any fun x => c.containsFVar x.fvarId!
          let mut printed := #[]
          for c in conds do
            let c' ← markPreds env c
            let s := toString (← withOptions (fun o => (o.set `pp.coercions.types true
              |>.set `pp.analyze true |>.set `pp.numericTypes true
              |>.set `pp.funBinderTypes true)) (ppExpr c'))
            let ok ← roundtrips s c (c' != c)
            printed := printed.push s!"\{\"cond\":{jsonStr s},\"roundtrip\":{ok}}"
          let binders := names.map fun (n, expl) =>
            s!"\{\"name\":{jsonStr n.toString},\"explicit\":{expl}}"
          logInfo m!"WD_CONDS \{\"decl\":{jsonStr decl.toString},\"renamed\":{renamed},\
            \"simplified\":{simplified},\"binders\":[{",".intercalate binders.toList}],\
            \"conds\":[{",".intercalate printed.toList}]}"

end WellDefinedDump
