import Lean

/-!
# Well-definedness conditions on term patterns

Mathlib often makes partial functions total by returning junk values outside their natural
domain (e.g. `riemannZeta : ℂ → ℂ` at its pole `s = 1`, or `x / 0 = 0`). Well-definedness
conditions record on which arguments a function produces a meaningful value. They are stored as
*patterns*:

```lean
declare_well_defined (a b : ℕ) : a / b if [b ≠ 0]
declare_well_defined (a b : ℕ) : a - b if [b ≤ a]
declare_well_defined {α : Type*} [DivisionRing α] (a b : α) : a / b if [b ≠ 0]
declare_well_defined (s : ℂ) : riemannZeta s if [s ≠ 1]
```

Each declaration records a pattern (a term with a constant at its head, typically written in the
notation it is used with) together with conditions over the pattern's variables. Patterns are
indexed by their head constant, which has to agree syntactically; the arguments are matched up to
reducible-and-instance transparency. Instance arguments are solved by unification or type class
synthesis, so a single declaration can cover all instances of a class.

If several patterns match a term, the most specific ones are used; if several are equally
specific, all of their conditions apply. Patterns for a partial application (`f x` for the term
`f x y`) are not compared with those for the full application: the conditions of the most specific
patterns for each number of arguments all apply. Declarations can be `local` or `scoped`, and the
same pattern may be declared in several modules.

These declarations are trusted: the conditions are not checked against the declaration's value.
For a definition of the current module, use `@[well_defined if ...]` instead, which also checks
that the conditions make its value well defined, see `WellDefined.Attribute`.
-/

namespace WellDefined

universe u v

open Lean Meta Elab Term Command

/-- `DefinedAt e` may be used in well-definedness conditions to require that the expression `e`
is well defined, typically a *function argument* `f` applied to some points, e.g.
```lean
declare_well_defined {f : ℂ → ℂ} {s : ℂ} :
    DifferentiableAt ℂ f s if [∀ᶠ y in nhds s, DefinedAt (f y)]
declare_well_defined (f : ℕ → ℕ → ℕ) (a b : ℕ) : apply2 f a b if DefinedAt (f a b)
```
When checking a statement, it is replaced by the well-definedness conditions of `e`, and an
argument `f` with `DefinedAt (f y₁ … yₙ)` in the conditions (`f` *delegated*) is not required to be
well defined everywhere. A condition built only from `DefinedAt`s (under binders, `∧` and
operations like `∀ᶠ`) must hold when they all hold: it is dropped when `f` is well defined
everywhere it mentions. Outside of conditions it is just `True` (irreducible, so that a
discharger cannot prove it by unfolding). A function *parameter* `f` of a definition may be
constrained by `DefinedAt (f x₁ … xₙ)` in the definition's own conditions; its value is then
checked to apply `f` only where `DefinedAt (f a₁ … aₙ)` holds. -/
@[irreducible] def DefinedAt {α : Sort u} (_e : α) : Prop :=
  True

/-- Elaborate `conds` as propositions. -/
def elabConditions (conds : Array Term) : TermElabM (Array Expr) :=
  conds.mapM fun c => withRef c do
    let e ← elabTermEnsuringType c (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar then
      throwError "could not fully elaborate the condition{indentExpr e}"
    return e

/-- Well-definedness conditions: a list `[c₁, …, cₙ]`, or a single condition `c` without brackets
(a single condition starting with a list literal needs the brackets, `[[1, 2] ≠ []]`). -/
syntax wellDefinedConds := ("[" term,* "]") <|> term

/-- The conditions of a `wellDefinedConds` syntax node. -/
def wellDefinedCondsTerms (stx : Syntax) : Array Term :=
  -- Unwrap the `wellDefinedConds` node to the chosen alternative.
  let stx := if stx.getKind == ``wellDefinedConds then stx[0] else stx
  if (stx.getKind == groupKind || stx.getKind == nullKind) && stx.getNumArgs == 3 &&
      stx[0].isToken "[" then
    stx[1].getSepArgs.map (⟨·⟩)
  else
    #[⟨stx⟩]

/-- A well-definedness pattern. -/
structure PatternEntry where
  /-- The head constant of the pattern. -/
  head : Name
  /-- The discrimination tree keys of the pattern (only used to measure its specificity; they
  ignore instance arguments). -/
  keys : Array DiscrTree.Key
  /-- The universe parameters of the pattern. -/
  levelParams : List Name
  /-- The pattern, as a closed term `fun xs => p`. -/
  pattern : Expr
  /-- The conditions, each a closed term `fun xs => cᵢ`. -/
  conds : Array Expr
  deriving Inhabited, BEq

/-- Environment extension storing the well-definedness patterns. It is scoped, so that patterns
can be `local` or `scoped`. -/
initialize wellDefinedPatternExt :
    SimpleScopedEnvExtension PatternEntry (NameMap (Array PatternEntry)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m e =>
      let es := (m.find? e.head).getD #[]
      if es.contains e then m else m.insert e.head (es.push e)
    initial := {}
  }

/-- The patterns with head constant `c`. -/
def patternsFor (env : Environment) (c : Name) : Array PatternEntry :=
  ((wellDefinedPatternExt.getState env).find? c).getD #[]

/-- The declaration type `type` with reducible function types (e.g. `abbrev F := ℕ → ℕ`) unfolded,
so that `forallTelescope` sees all of the declaration's arguments. -/
partial def unfoldArrowAliases (type : Expr) : MetaM Expr :=
  forallTelescope type fun xs body => do
    let body' ← whnfR body
    if body'.isForall then mkForallFVars xs (← unfoldArrowAliases body') else return type

/-- Build the pattern entry for the pattern `p` with conditions `cs`, both in terms of the
variables `xs`. -/
def mkPatternEntry (xs : Array Expr) (p : Expr) (cs : Array Expr) (ref : Syntax) :
    TermElabM PatternEntry := do
  let p ← instantiateMVars p
  for x in xs do
    unless (← x.fvarId!.getBinderInfo).isInstImplicit || p.containsFVar x.fvarId! do
      throwError "the variable '{x}' does not occur in the pattern{indentExpr p}"
  let pattern ← levelMVarToParam (← mkLambdaFVars xs p)
  let conds ← cs.mapM fun c => do levelMVarToParam (← mkLambdaFVars xs (← instantiateMVars c))
  let pattern ← instantiateMVars pattern
  let conds ← conds.mapM instantiateMVars
  if pattern.hasMVar || conds.any (·.hasMVar) then
    throwError "could not fully elaborate the pattern and its conditions"
  -- Matching only determines the universe levels occurring in the pattern.
  let levelParams := (collectLevelParams {} pattern).params
  for c in conds do
    for l in (collectLevelParams {} c).params do
      unless levelParams.contains l do
        throwErrorAt ref "the universe level '{l}' of the condition{indentExpr c}\n\
          does not occur in the pattern{indentExpr pattern}"
  let (head, keys) ← withReducible do
    let (_, _, p) ← lambdaMetaTelescope pattern
    return (p.getAppFn.constName?, ← DiscrTree.mkPath p)
  let some head := head
    | throwErrorAt ref "the head of the pattern must be a constant"
  return { head, keys, levelParams := levelParams.toList, pattern, conds }

/-- The section variables among `vars` that occur in `es`, together with the section variables
their types depend on (in the order of `vars`). -/
def usedSectionVars (vars : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut used : FVarIdSet := {}
  for v in vars do
    if es.any (·.containsFVar v.fvarId!) then used := used.insert v.fvarId!
  let mut changed := true
  while changed do
    changed := false
    for v in vars do
      if used.contains v.fvarId! then
        let t ← instantiateMVars (← inferType v)
        for w in vars do
          if !used.contains w.fvarId! && t.containsFVar w.fvarId! then
            used := used.insert w.fvarId!; changed := true
  return vars.filter (used.contains ·.fvarId!)

/-- Register a pattern. Warns if the same pattern is already registered with different
conditions (both then apply). -/
def addPattern {m : Type → Type} [Monad m] [MonadEnv m] [MonadResolveName m] [MonadLog m]
    [AddMessageContext m] [MonadOptions m] (entry : PatternEntry) (kind : AttributeKind) :
    m Unit := do
  let others := (patternsFor (← getEnv) entry.head).filter fun e =>
    e.pattern == entry.pattern && e.conds != entry.conds
  unless others.isEmpty do
    logWarning m!"the pattern{indentExpr entry.pattern}\nalready has other well-definedness \
      conditions; all of them apply"
  wellDefinedPatternExt.add entry kind

/-- `declare_well_defined (x : α) … : p if [c₁, …]` records that the term `p` (in which the
variables `x …` occur) is only well defined when the `cᵢ` hold; a single condition can be given
without brackets, `declare_well_defined (n : ℕ) : Nat.minFac n if n ≠ 1`. It may be prefixed
with `local` or `scoped`. If several patterns match a term, the most specific ones are used, and
the conditions of equally specific patterns are combined. Section variables (`variable`) can be
used in the pattern instead of binders. -/
syntax (name := declareWellDefined) Lean.Parser.Term.attrKind
  "declare_well_defined" (ppSpace bracketedBinder)* " : " term " if " wellDefinedConds : command

@[command_elab declareWellDefined, inherit_doc declareWellDefined]
def elabDeclareWellDefined : CommandElab := fun stx => do
  let `($k:attrKind declare_well_defined $bs* : $pat if $conds:wellDefinedConds) := stx
    | throwUnsupportedSyntax
  let kind ← liftMacroM <| toAttributeKind k
  -- Section variables occurring in the pattern (or the binders' types) are included.
  let entry ← runTermElabM fun vars => withoutErrToSorry <| elabBinders bs fun xs => do
    let p ← elabTerm pat none
    let cs ← (wellDefinedCondsTerms conds).mapM fun c => elabTermEnsuringType c (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    let cs ← cs.mapM instantiateMVars
    let used ← usedSectionVars vars (#[p] ++ cs ++ (← xs.mapM (inferType ·)))
    mkPatternEntry (used ++ xs) p cs pat
  addPattern entry kind

/-- Instantiate a closed term `fun xs => t` over the variables of the pattern of `entry` with the
universe levels `us` and the values `ms` of the variables. -/
def PatternEntry.instantiate (entry : PatternEntry) (us : List Level) (ms : Array Expr)
    (t : Expr) : Expr :=
  (t.instantiateLevelParams entry.levelParams us).beta ms

/-- Beta-reduce the redexes in `e` (e.g. `valid xs i` for an instance-determined
`valid := fun as i => i < as.length`), except at the head of a `DefinedAt t`: in
`DefinedAt ((fun y => …) x)` the `fun` is the function argument that the atom delegates. -/
partial def betaOutsideDefinedAt (e : Expr) : Expr :=
  if e.isAppOfArity ``DefinedAt 2 then
    let t := e.appArg!
    mkApp e.appFn! (mkAppN t.getAppFn (t.getAppArgs.map betaOutsideDefinedAt))
  else
  match e with
  | .app .. =>
    (mkAppN (betaOutsideDefinedAt e.getAppFn) (e.getAppArgs.map betaOutsideDefinedAt)).headBeta
  | .lam n t b bi => .lam n (betaOutsideDefinedAt t) (betaOutsideDefinedAt b) bi
  | .forallE n t b bi => .forallE n (betaOutsideDefinedAt t) (betaOutsideDefinedAt b) bi
  | .letE n t v b nd =>
    .letE n (betaOutsideDefinedAt t) (betaOutsideDefinedAt v) (betaOutsideDefinedAt b) nd
  | .mdata d b => .mdata d (betaOutsideDefinedAt b)
  | .proj s i b => .proj s i (betaOutsideDefinedAt b)
  | _ => e

/-- Try to match `e` against the pattern of `entry`. On success, `k` is applied to the universe
levels and values of the pattern's variables, and its results are returned (if they are fully
determined by the match). -/
def PatternEntry.matchWith? (entry : PatternEntry) (e : Expr)
    (k : List Level → Array Expr → Array Expr) : MetaM (Option (Array Expr)) :=
  withNewMCtxDepth do
    let us ← entry.levelParams.mapM fun _ => mkFreshLevelMVar
    let (ms, bis, p) ←
      lambdaMetaTelescope (entry.pattern.instantiateLevelParams entry.levelParams us)
    -- The arguments are matched up to reducible-and-instances transparency, but the type of a
    -- value assigned to a pattern variable is checked up to default transparency, as the
    -- elaborator accepted it: `![…] : Fin 3 → ℂ` is an argument of type `ZMod 3 → ℂ`.
    let typesUpToDefault := (·.set `backward.isDefEq.respectTransparency.types false)
    unless ← withOptions typesUpToDefault (withReducibleAndInstances (isDefEq p e)) do
      return none
    -- Instance arguments not determined by unification are synthesized.
    for m in ms, bi in bis do
      if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
        let some inst ← synthInstance? (← inferType m) | return none
        unless ← isDefEq m inst do return none
    -- The values are instantiated before they are substituted: `instantiateMVars` would
    -- beta-reduce `DefinedAt (?f x)`, losing the function argument `?f := fun y => …`. The other
    -- redexes are reduced as `instantiateMVars` would.
    let ms ← ms.mapM instantiateMVars
    let us ← us.mapM instantiateLevelMVars
    let rs := (k us ms).map betaOutsideDefinedAt
    if rs.any (·.hasMVar) then return none
    return rs

/-- Try to match `e` against the pattern of `entry`, returning the instantiated conditions. -/
def PatternEntry.match? (entry : PatternEntry) (e : Expr) : MetaM (Option (Array Expr)) :=
  entry.matchWith? e fun us ms => entry.conds.map (entry.instantiate us ms)

/-- The specificity of a pattern: the number of its keys that are not wildcards. -/
def PatternEntry.specificity (entry : PatternEntry) : Nat :=
  entry.keys.foldl (fun n k => if k matches .star then n else n + 1) 0

/-- The patterns matching `e` or `e` without some trailing arguments, and their combined
instantiated conditions. For each number of arguments, only the most specific matching patterns
are used; the conditions of all of these are combined (so a pattern `f x y` does not hide the
conditions of a pattern `f x`, which concern the partial application `f x`). -/
def patternConditionsAt? (e : Expr) : MetaM (Option (Array PatternEntry × Array Expr)) := do
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  -- Candidates with the number of trailing arguments of `e` they do not cover.
  let cands := (patternsFor (← getEnv) c).zipIdx.filterMap fun (entry, i) =>
    let n := entry.pattern.getLambdaBody.getAppNumArgs
    if n ≤ args.size then some (entry, args.size - n, i) else none
  -- Covering the most arguments first, then most specific, then in declaration order.
  let cands := cands.qsort fun (a, m, i) (b, n, j) =>
    m < n || (m == n && (a.specificity > b.specificity ||
      (a.specificity == b.specificity && i < j)))
  let mut best : Option (Nat × Nat) := none
  let mut entries := #[]
  let mut conds := #[]
  for (entry, extra, _) in cands do
    if let some (bExtra, bSpec) := best then
      if bExtra == extra && bSpec != entry.specificity then continue
    let e' := mkAppN e.getAppFn (args.extract 0 (args.size - extra))
    if let some cs ← entry.match? e' then
      best := some (extra, entry.specificity)
      entries := entries.push entry
      for c in cs do
        unless conds.contains c do conds := conds.push c
  return if entries.isEmpty then none else some (entries, conds)

end WellDefined
