module

public import WellDefined.Pattern

/-!
# Looking up the well-definedness conditions of a term

`resolveWellDefined? e` looks for well-definedness patterns matching `e`; if there are none, it
unfolds one instance projection (e.g. `a / b` ~> `Div.div a b` ~> `Nat.div a b`) and tries again.
Consequently, conditions on the function implementing an instance (e.g. `Nat.div`) also cover the
notation using it.

`#well_defined_at e` prints the result, `#well_defined foo` prints the conditions of `foo`.
-/

public meta section

namespace WellDefined

open Lean Meta Elab Term Command

/-- Where a set of well-definedness conditions comes from. -/
inductive Source where
  /-- The (equally specific) patterns whose conditions are combined. -/
  | patterns (patterns : Array Expr)

/-- The result of `resolveWellDefined?`. -/
structure Resolution where
  /-- Where the conditions come from. -/
  source : Source
  /-- The form of the term (after unfolding instances) at which the conditions were found. -/
  term : Expr
  /-- The conditions. -/
  conds : Array Expr

/-- Find the well-definedness conditions of `e`, unfolding at most `fuel` instance projections
at the head of `e`. -/
partial def resolveWellDefined? (e : Expr) (fuel := 8) : MetaM (Option Resolution) := do
  if let some (entries, conds) ← patternConditionsAt? e then
    return some { source := .patterns (entries.map (·.pattern)), term := e, conds }
  if fuel == 0 then return none
  let some e' ← unfoldProjInst? e | return none
  resolveWellDefined? e' (fuel - 1)

/-- The well-definedness conditions of `e`, if any are known. See `resolveWellDefined?`. -/
def wellDefinedConditionsAt? (e : Expr) : MetaM (Option (Array Expr)) :=
  return (← resolveWellDefined? e).map (·.conds)

/-- Whether `decl` has well-definedness patterns and, applied to the binders of its type, no
conditions: it is marked with `@[well_defined]` without conditions (i.e. was reviewed as always
well defined). A declaration without patterns is treated as always well defined as well, but is
not marked. -/
def isMarkedAlwaysWellDefined (decl : Name) : MetaM Bool := do
  let info ← getConstInfo decl
  forallTelescope (← unfoldArrowAliases info.type) fun xs _ => do
    let app := mkAppN (.const decl (info.levelParams.map mkLevelParam)) xs
    let some r ← resolveWellDefined? app (fuel := 0) | return false
    return r.conds.isEmpty

instance : ToMessageData Source where
  toMessageData
    | .patterns #[p] => m!"the pattern{indentExpr p}"
    | .patterns ps => m!"the patterns{indentD (.joinSep (ps.toList.map .ofExpr) "\n")}"

/-- Run `k` with the arguments `xs` of `decl` named like the variables of a pattern `decl ys` (for
distinct variables `ys`), if there is one: e.g. named by `@[well_defined n if ...]` for a point-free
definition, whose arguments are otherwise inaccessible. -/
def withPatternNames {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadLCtx m]
    [MonadLiftT MetaM m] [MonadControlT MetaM m] (decl : Name) (xs : Array Expr) (k : m α) :
    m α := do
  let full := (patternsFor (← getEnv) decl).find? fun e =>
    let args := e.pattern.getLambdaBody.getAppArgs
    args.size == xs.size && args.all (·.isBVar) && args.toList.eraseDups.length == args.size
  let some e := full | k
  let mut p := e.pattern
  let mut names := #[]
  while p.isLambda do
    names := names.push p.bindingName!
    p := p.bindingBody!
  let mut lctx ← getLCtx
  for x in xs, a in p.getAppArgs do
    if let .bvar j := a then
      if h : j < names.size then
        -- Arguments given explicitly (see `#well_defined_obligations`) are not renamed.
        if x.isFVar then lctx := lctx.setUserName x.fvarId! names[names.size - 1 - j]
  withLCtx lctx (← getLocalInstances) k

/-- `#well_defined_at e` prints the well-definedness conditions of the term `e` and where they
come from. Section variables may be used in `e`. -/
elab "#well_defined_at " t:term : command => runTermElabM fun _ => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let some r ← resolveWellDefined? e
    | logInfo m!"no well-definedness conditions are known for{indentExpr e}"
  let conds := if r.conds.isEmpty then m!"{indentD "True"}"
    else indentD (.joinSep (r.conds.toList.map .ofExpr) "\n")
  let via := if r.term == e then m!"" else m!"\nafter unfolding to{indentExpr r.term}"
  logInfo m!"{e} is well defined if{conds}\nby {r.source}{via}"

/-- `#well_defined foo` prints the conditions under which `foo` (applied to the binders of its
type) is well defined. -/
elab "#well_defined " id:ident : command => liftTermElabM do
  let decl ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo decl
  forallTelescope (← unfoldArrowAliases info.type) fun xs _ => withPatternNames decl xs do
    let app := mkAppN (.const decl (info.levelParams.map mkLevelParam)) xs
    let some r ← resolveWellDefined? app
      | logInfo m!"{app} is always well defined (no conditions are known)"
    if r.conds.isEmpty then
      logInfo m!"{app} is always well defined"
    else
      logInfo m!"{app} is well defined if{indentD (.joinSep (r.conds.toList.map .ofExpr) "\n")}"

end WellDefined
