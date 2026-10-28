import WellDefinedOld.Pattern

/-!
# The `well_defined` attribute

For a declaration of the current module, `@[well_defined if [c₁, …, cₙ]]` is a shorthand for
`declare_well_defined (xs) : foo xs if [c₁, …, cₙ]`, where `xs` are the binders of `foo`'s type:

```lean
@[well_defined if [b ≠ 0]]
def myDiv (a b : Nat) : Nat := a / b
```

The conditions may refer to the binders by name. The attribute can be `local` or `scoped`.

The conditions *define* when a use of the declaration is fine; they are not checked against its
body:
* `@[well_defined]` without conditions: well defined on all inputs. A declaration without any
  tag is treated the same way; the tag records that it was reviewed (`isMarkedAlwaysWellDefined`).
* `@[well_defined if [c₁, …]]`: well defined where the `cᵢ` hold.
* `@[well_defined for body]`: well defined where its parameters, its type and its body are. The
  well-definedness obligations of the types of its parameters, its result type and its body become
  the predicate `foo.WellDefinedAt`, so no junk value is hidden by accident.
  `@[well_defined for body if [c₁, …]]` additionally requires the `cᵢ`.

`well_defined_iff` (in `WellDefined.Statement`) replaces the conditions of a declaration by
simpler ones, proving that they are equivalent; e.g. `well_defined_iff (xs) : foo xs if []` proves
that the body of a `for body` definition is well defined on all inputs.

Declarations of other modules are given conditions with `declare_well_defined`, where the
variables are spelled out.

`#well_defined foo` prints the conditions of `foo`.
-/

namespace WellDefined

open Lean Meta Elab Term Command

/-- `if [c₁, …, cₙ]`: explicit well-definedness conditions. -/
syntax wellDefinedIf := " if " wellDefinedConds

/-- `for body`, optionally followed by `if [c₁, …, cₙ]`: the obligations of the body (and the
explicit conditions) are the well-definedness conditions. -/
syntax wellDefinedForBody := " for " &"body" (wellDefinedIf)?

/-- The explicit conditions of a `wellDefinedIf` node. -/
def wellDefinedIfTerms (stx : Syntax) : Array Term :=
  -- `" if " wellDefinedConds`
  wellDefinedCondsTerms stx[1]

/-- The explicit conditions of a `wellDefinedForBody` node (none without `if`). -/
def wellDefinedForBodyTerms (stx : Syntax) : Array Term :=
  -- `" for " "body" (wellDefinedIf)?`
  match stx[2].getOptional? with
  | some i => wellDefinedIfTerms i
  | none => #[]

/--
`@[well_defined if [c₁, …, cₙ]]` records that a `def`, `abbrev`, `opaque`, `axiom` or constructor
of the current module only produces meaningful values when the propositions `cᵢ` hold (a single
condition can be given without brackets, `@[well_defined if b ≠ 0]`). The conditions may refer to
the binders of the declaration by name. It is a shorthand for
`declare_well_defined (xs) : foo xs if [c₁, …, cₙ]`.

`@[well_defined]` without conditions records that the declaration is well defined on all inputs
(without checking its body; for that, use `@[well_defined for body]` and `well_defined_iff`).

`@[well_defined for body]` (for a non-recursive `def`) takes as conditions the well-definedness
obligations of the types of its parameters, its result type and its body (not for a proof),
packaged as the generated predicate `foo.WellDefinedAt`: the definition is well defined exactly
where its parameters, type and body are. All obligations are kept, also trivial ones, so that
the conditions are exactly what the code shows; `well_defined_iff` simplifies them (e.g.
`well_defined_iff (xs) : foo xs if []` proves that the body is well defined on all inputs). With
`set_option well_defined.forBodyAutoDischarge true`, obligations closed by `wd_discharger` are
dropped instead. The conditions are
computed once, with the patterns known at that point. `@[well_defined for body if [c₁, …]]`
takes the `cᵢ` and the obligations of the body. `well_defined_iff` can then prove that they are
equivalent to simpler conditions.

`@[well_defined x y if [...]]` first names the explicit arguments `x y …` in order (`_` keeps a
name), which is needed for point-free definitions like `def f : ℕ → ℕ := …`.
-/
syntax (name := well_defined) "well_defined" (ppSpace binderIdent)*
  (wellDefinedForBody <|> wellDefinedIf)? : attr

/-- How the conditions of `@[well_defined]` are given. -/
inductive ConditionSpec where
  /-- Explicit conditions. -/
  | terms (conds : Array Term)
  /-- Explicit conditions and the obligations of the body (`@[well_defined for body if …]`). -/
  | body (conds : Array Term)

/-- Computes the well-definedness obligations of the body of the definition `info` applied to
`xs`, assuming the explicit conditions (the third argument), that are not closed automatically,
and the `well_defined_iff` lemmas they rely on. Set by `WellDefined.Statement`. -/
initialize bodyConditionsRef :
    IO.Ref (ConstantInfo → Array Expr → Array Expr → TermElabM (Array Expr × Array Name)) ←
  IO.mkRef fun _ _ _ => throwError "`well_defined for body` requires `WellDefined.Statement`"

/-- Run `k` in a local context where the explicit fvars among `xs` are renamed to `names` (in
order, `_` keeps a name). -/
def withArgNames {α : Type} (decl : Name) (xs : Array Expr) (names : Array Syntax)
    (k : TermElabM α) : TermElabM α := do
  let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
  if names.size > explicit.size then
    throwError "too many argument names: '{.ofConstName decl}' has only {explicit.size} \
      explicit argument(s), but {names.size} name(s) were given"
  let mut lctx ← getLCtx
  for n in names, x in explicit do
    if n[0].isIdent then
      lctx := lctx.setUserName x.fvarId! n[0].getId
  withLCtx lctx (← getLocalInstances) k

/-- The pattern entry for `@[well_defined for body if [conds]]` on the definition `info`, in the
local context of its arguments `xs`: the explicit conditions, then the obligations of the body
(as `foo.WellDefinedAt xs`, see `bodyConditionsRef`). -/
def mkForBodyEntry (info : ConstantInfo) (xs : Array Expr) (conds : Array Term) (ref : Syntax) :
    TermElabM PatternEntry := do
  unless info matches .defnInfo _ do
    throwError "`well_defined for body` can only be applied to a `def` or `abbrev`, but \
      '{.ofConstName info.name}' is not one"
  let app := mkAppN (.const info.name (info.levelParams.map mkLevelParam)) xs
  let cs ← elabConditions conds
  -- Check the explicit conditions before generating `foo.WellDefinedAt`.
  discard <| mkPatternEntry xs app cs ref
  let (bs, lemmas) ← (← bodyConditionsRef.get) info xs cs
  mkPatternEntry xs app (cs ++ bs) ref lemmas

/-- Register the conditions `spec` for the declaration `decl` of the current module, naming its
explicit arguments `names`. -/
def addWellDefined (decl : Name) (names : Array Syntax) (spec : ConditionSpec)
    (kind : AttributeKind) : AttrM Unit := do
  let info ← getConstInfo decl
  unless info matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _ | .ctorInfo _ do
    throwError "`well_defined` can only be applied to a `def`, `abbrev`, `opaque`, `axiom` or \
      constructor, but '{.ofConstName decl}' is not one"
  if ((← getEnv).getModuleIdxFor? decl).isSome then
    throwError "`well_defined` can only be applied to declarations of the current module; use \
      `declare_well_defined (x : α) … : {.ofConstName decl} x … if [...]` instead"
  -- The conditions may name the universe parameters of `decl`.
  let entry ← MetaM.run' <| TermElabM.run' <| withLevelNames info.levelParams <|
      withoutErrToSorry do
    forallTelescope (← unfoldArrowAliases info.type) fun xs _ => withArgNames decl xs names do
      match spec with
      | .terms conds =>
        let us := info.levelParams.map mkLevelParam
        mkPatternEntry xs (mkAppN (.const decl us) xs) (← elabConditions conds) (← getRef)
      | .body conds => mkForBodyEntry info xs conds (← getRef)
  addPattern entry kind

/-- Register `decl` (of any module) as well defined where its body is and the conditions `conds`
hold, as for `@[well_defined for body if [conds]]`, naming its arguments `names`. -/
def addWellDefinedForBody (decl : Name) (names : Array Name) (conds : Array Term)
    (kind : AttributeKind) : CoreM Unit := do
  let info ← getConstInfo decl
  let entry ← MetaM.run' <| TermElabM.run' <| withLevelNames info.levelParams <|
      withoutErrToSorry do
    forallTelescope (← unfoldArrowAliases info.type) fun xs _ => do
      let mut lctx ← getLCtx
      for x in xs, n in names do
        lctx := lctx.setUserName x.fvarId! n
      withLCtx lctx (← getLocalInstances) do
        mkForBodyEntry info xs conds (← getRef)
  addPattern entry kind

/-- `declare_well_defined (xs) : foo xs for body` declares that `foo` (e.g. an imported
definition) is well defined exactly where its body is, like `@[well_defined for body]`: its
conditions are inferred from the body and packaged as `foo.WellDefinedAt`, which is generated in
the current module. `declare_well_defined (xs) : foo xs for body if [c₁, …]` additionally requires
the `cᵢ`, which may refer to the variables `xs`. The pattern must be `foo` applied to all of its
arguments, which are named by the binders. Since `foo.WellDefinedAt` is a declaration, this should
be done in only one module for each `foo`; declaring it again (e.g. after a `local` declaration)
reuses `foo.WellDefinedAt`, which requires the explicit conditions it was generated with (its
obligations assume them). Like the predicate, the conditions are computed once, with the
patterns known at that point: patterns declared later (e.g. for functions used in the body) are
not taken into account. -/
syntax (name := declareWellDefinedForBody) Lean.Parser.Term.attrKind
  "declare_well_defined" (ppSpace bracketedBinder)* " : " termBeforeFor wellDefinedForBody : command

@[command_elab declareWellDefinedForBody, inherit_doc declareWellDefinedForBody]
def elabDeclareWellDefinedForBody : CommandElab := fun stx => do
  -- `attrKind "declare_well_defined" binders* ":" pattern wellDefinedForBody` (the pattern is
  -- parsed by `termBeforeFor`, which has no syntax kind to match on in a quotation)
  let kind ← liftMacroM <| toAttributeKind stx[0]
  let bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := stx[2].getArgs.map (⟨·⟩)
  let pat : Term := ⟨stx[4]⟩
  let conds := wellDefinedForBodyTerms stx[5]
  let (decl, names) ← runTermElabM fun vars => withoutErrToSorry <| elabBinders bs fun xs => do
    let p ← elabTerm pat none
    synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    -- Section variables occurring in the pattern (or the binders' types) are included.
    let xs := (← usedSectionVars vars (#[p] ++ (← xs.mapM (inferType ·)))) ++ xs
    let .const decl _ := p.getAppFn
      | throwErrorAt pat "the pattern must be a definition applied to all of its arguments"
    let info ← getConstInfo decl
    unless info matches .defnInfo _ do
      throwErrorAt pat "`for body` can only be used for a `def` or `abbrev`, but \
        '{.ofConstName decl}' is not one"
    let args := p.getAppArgs
    let arity := (← unfoldArrowAliases info.type).getForallArity
    unless args.all (·.isFVar) && args.toList.eraseDups.length == args.size &&
        xs.all args.contains && args.size == arity do
      throwErrorAt pat "the pattern must be '{.ofConstName decl}' applied to all of its \
        arguments, as variables"
    return (decl, ← args.mapM fun a => return (← a.fvarId!.getDecl).userName)
  -- The conditions are elaborated with the arguments of `decl`, named like the binders.
  liftCoreM <| addWellDefinedForBody decl names conds kind

initialize registerBuiltinAttribute {
  name := `well_defined
  descr := "records the conditions under which a definition produces meaningful values"
  -- After compilation, so that the unfolding equation used by `for body` can be generated.
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    -- `"well_defined" binderIdent* (wellDefinedForBody <|> wellDefinedIf)?`
    let names := stx[1].getArgs
    let spec ← match stx[2].getOptional? with
      | none => pure (.terms #[])
      | some s =>
        if s.getKind == ``wellDefinedIf then pure (.terms (wellDefinedIfTerms s))
        else if s.getKind == ``wellDefinedForBody then pure (.body (wellDefinedForBodyTerms s))
        else throwUnsupportedSyntax
    addWellDefined decl names spec kind
}

end WellDefined
