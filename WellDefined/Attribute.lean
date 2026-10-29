module

public import WellDefined.Check

/-!
# The `well_defined` attribute

`@[well_defined if [c₁, …, cₙ]]` does two things at once:

1. It *defines* when the declaration is well defined: exactly where the conditions `cᵢ` hold. Uses
   of the declaration have to establish them. They are read off the tag and never change; they
   need only be sufficient, not necessary.
2. It *checks* that the declaration is well defined assuming its conditions (see
   `WellDefined.Check`): the types of its parameters and its result type, the conditions
   themselves and its value. The obligations are closed by `wd_discharger` (`grind`); the
   remaining ones by the tactic given with `by`, like `decreasing_by`. On success, the certificate
   `foo.well_defined` is added.

```lean
@[well_defined if n ≠ 0]           -- `n - 1` needs `1 ≤ n`, which `grind` proves from `n ≠ 0`
def subOne (n : ℕ) : ℕ := n - 1

@[well_defined if 0 ≤ x by positivity]
def f (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

@[well_defined] theorem foo : … := …      -- checks the statement (not the proof)
```

The conditions may refer to the binders by name, and to universe parameters. A function
parameter `f` may be constrained by `DefinedAt (f x)` in the conditions; the value may then only
apply `f` where this holds. The attribute can be `local` or `scoped` (for the conditions; the
check and the certificate are global).

`set_option well_defined.checkValues false` skips checking the value: the conditions are then
trusted to make the value well defined. The linter `linter.wellDefined.uncheckedValue` warns
about this.

Declarations of other modules are given (trusted) conditions with `declare_well_defined`, where
the variables are spelled out. A declaration without any tag is treated as always well defined
(the linter `linter.wellDefined.untagged` warns about untagged definitions that use tagged terms,
see `WellDefined.Linter`).

`#well_defined foo` prints the conditions of `foo`.
-/

public meta section

namespace WellDefined

open Lean Meta Elab Term Command

register_option linter.wellDefined.uncheckedValue : Bool := {
  defValue := true
  descr := "warn when `@[well_defined]` is applied to a definition with \
    `well_defined.checkValues false`, i.e. without checking that its conditions make its value \
    well defined"
}

/-- `if [c₁, …, cₙ]`: the well-definedness conditions. -/
syntax wellDefinedIf := " if " wellDefinedConds

/-- `by tac`: proves the well-definedness obligations that `wd_discharger` does not close. (A `by`
term node, so that the macros in `tac` are not expanded with the attribute, which would hide the
original tactics from the info trees and linters.) -/
syntax wellDefinedBy := Lean.Parser.Term.byTactic

/--
`@[well_defined if [c₁, …, cₙ]]` records that a `def`, `abbrev`, `opaque`, `axiom` or constructor
of the current module only produces meaningful values when the propositions `cᵢ` hold (a single
condition can be given without brackets, `@[well_defined if b ≠ 0]`), and checks that its
parameters' types, its result type, the conditions and its value are well defined assuming the
`cᵢ`. The conditions may refer to the binders of the declaration by name. `@[well_defined]`
without conditions records that the declaration is well defined on all inputs, and checks this.

On a `theorem`, `@[well_defined]` (without conditions) checks that its statement is well defined.

The obligations are closed by `wd_discharger`; `@[well_defined … by tac]` runs `tac` on the
remaining ones (`#well_defined_obligations foo` shows the conditions of `foo` and the obligations
that do not follow directly from them).

`@[well_defined x y if [...]]` first names the explicit arguments `x y …` in order (`_` keeps a
name), which is needed for point-free definitions like `def f : ℕ → ℕ := …`.
-/
syntax (name := well_defined) "well_defined" (ppSpace binderIdent)* (wellDefinedIf)?
  (wellDefinedBy)? : attr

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

/-- Fail if the value of `info` uses another definition of its mutual block that has no
well-definedness conditions yet: it would silently be treated as always well defined. -/
def checkMutualPartners (info : ConstantInfo) : MetaM Unit := do
  let .defnInfo d := info | return
  if d.all.length ≤ 1 then return
  -- The value as checked (from the unfolding equation, where the recursive calls are visible).
  let some v ← forallTelescope (← unfoldArrowAliases info.type) fun ys _ => valueOf? info ys
    | return
  for p in d.all do
    if p == info.name || !(patternsFor (← getEnv) p).isEmpty then continue
    if (v.find? (·.isConstOf p)).isSome then
      throwError "the value of '{.ofConstName info.name}' uses '{.ofConstName p}' of the same \
        mutual block, which has no well-definedness conditions yet; declare them first with \
        `declare_well_defined trusted`, then tag '{.ofConstName info.name}' with \
        `attribute [well_defined …] {.ofConstName info.name}`"

/-- Register the conditions `conds` for the declaration `decl` of the current module, naming its
explicit arguments `names`, and check that `decl` is well defined assuming them (closing the
remaining obligations with `tac?`). -/
def addWellDefined (decl : Name) (names : Array Syntax) (conds? : Option (Array Term))
    (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (kind : AttributeKind) :
    AttrM Unit := do
  -- The handler runs in the public view for a public `decl`, where a theorem or a definition
  -- that is not exposed is an axiom.
  let info ← withoutExporting <| getConstInfo decl
  unless info matches .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ | .ctorInfo _ do
    throwError "`well_defined` can only be applied to a `def`, `abbrev`, `theorem`, `opaque`, \
      `axiom` or constructor, but '{.ofConstName decl}' is not one"
  if ((← getEnv).getModuleIdxFor? decl).isSome then
    throwError "`well_defined` can only be applied to declarations of the current module; use \
      `declare_well_defined (x : α) … : {.ofConstName decl} x … if [...]` instead"
  let isThm := info matches .thmInfo _
  if isThm && conds?.isSome then
    throwError "a theorem has no well-definedness conditions; `@[well_defined]` checks that its \
      statement is well defined"
  if (← getEnv).contains (certificateName decl) then
    throwError "cannot generate the certificate '{.ofConstName (certificateName decl)}': a \
      declaration with this name already exists (is '{.ofConstName decl}' already tagged \
      `@[well_defined]`?)"
  let ref ← getRef
  -- `withSaveInfoContext`: the info trees of `tac?` get a context (e.g. for linters).
  MetaM.run' <| TermElabM.run' <| withSaveInfoContext <| withLevelNames info.levelParams <|
      withoutErrToSorry do
    -- The conditions are registered before checking, so that recursive calls are checked
    -- against them. (If the check fails, they stay registered, which avoids follow-up errors.)
    unless isThm do
      -- The conditions may name the universe parameters of `decl`.
      let entry ← forallTelescope (← unfoldArrowAliases info.type) fun xs _ =>
        withArgNames decl xs names do
          let us := info.levelParams.map mkLevelParam
          mkPatternEntry xs (mkAppN (.const decl us) xs) (← elabConditions (conds?.getD #[])) ref
      addPattern entry kind
    let checkValues := well_defined.checkValues.get (← getOptions)
    if checkValues then withoutExporting <| checkMutualPartners info
    checkWellDefined decl tac?
    if !checkValues && info matches .defnInfo _ && !(← isProp info.type) then
      Linter.logLintIf linter.wellDefined.uncheckedValue ref m!"'{.ofConstName decl}' is tagged \
        `@[well_defined]` without checking that its conditions make its value well defined \
        (`well_defined.checkValues` is `false`)"

register_option linter.wellDefined.trusted : Bool := {
  defValue := true
  descr := "warn about `declare_well_defined trusted`, whose conditions are not checked"
}

/-- `declare_well_defined (x : α) … : p if [c₁, …]` records that the term `p` (in which the
variables `x …` occur) is only well defined when the `cᵢ` hold; a single condition can be given
without brackets, `declare_well_defined (n : ℕ) : Nat.minFac n if n ≠ 1`. It may be prefixed
with `local` or `scoped`. If several patterns match a term, the most specific ones are used, and
the conditions of equally specific patterns are combined. Section variables (`variable`) can be
used in the pattern instead of binders.

Like `@[well_defined if …]`, it checks that the pattern is well defined assuming its conditions:
the types of the variables, the conditions themselves (each assuming the previous ones) and the
value of `p` (the instance projection at its head unfolded, or the value of the definition at its
head, see `patternValue?`). The obligations are closed by `wd_discharger`, and `… by tac` runs `tac`
on the remaining ones (the conditions are `h_wd`, or `h_wd_1`, `h_wd_2`, …). A certificate is added
(see `patternCertificateName`). The conditions are registered even if the check fails.

`declare_well_defined trusted …` registers the conditions without any check; the linter
`linter.wellDefined.trusted` warns about it. -/
syntax (name := declareWellDefined) Lean.Parser.Term.attrKind
  "declare_well_defined" (&" trusted")? (ppSpace bracketedBinder)* " : " term " if "
  wellDefinedConds (wellDefinedBy)? : command

@[command_elab declareWellDefined, inherit_doc declareWellDefined]
def elabDeclareWellDefined : CommandElab := fun stx => do
  -- `attrKind "declare_well_defined" ("trusted")? binders* ":" term "if" conds (wellDefinedBy)?`
  let kind ← liftMacroM <| toAttributeKind stx[0]
  let trusted := !stx[2].isNone
  let bs := stx[3].getArgs
  let pat : Term := ⟨stx[5]⟩
  let conds : TSyntax ``wellDefinedConds := ⟨stx[7]⟩
  let tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) := stx[8].getOptional?.map (⟨·[0][1]⟩)
  if trusted then
    if let some tac := tac? then
      throwErrorAt tac "a `trusted` pattern is not checked, the tactic is not used"
  -- Section variables occurring in the pattern (or the binders' types) are included.
  let entry ← runTermElabM fun vars => withoutErrToSorry <| elabBinders bs fun xs => do
    let p ← elabTerm pat none
    let cs ← (wellDefinedCondsTerms conds).mapM fun c => elabTermEnsuringType c (mkSort .zero)
    synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    let cs ← cs.mapM instantiateMVars
    let used ← usedSectionVars vars (#[p] ++ cs ++ (← xs.mapM (inferType ·)))
    mkPatternEntry (used ++ xs) p cs pat
  -- Registered before checking, so that recursive calls are checked against it.
  addPattern entry kind
  if trusted then
    Linter.logLintIf linter.wellDefined.trusted stx m!"the conditions of the pattern\
      {indentExpr entry.pattern}\nare trusted: they are not checked to make it well defined"
  else
    -- A definition of this module whose value uses mutual partners without conditions would be
    -- checked as if they were always well defined.
    if let some info := ((← getEnv).setExporting false).find? entry.head then
      if ((← getEnv).getModuleIdxFor? entry.head).isNone &&
          well_defined.checkValues.get (← getOptions) then
        liftTermElabM <| checkMutualPartners info
    -- `withSaveInfoContext`: the info trees of `tac?` get a context (e.g. for linters).
    liftTermElabM <| withSaveInfoContext <| withLevelNames entry.levelParams <|
      checkPattern entry tac?

initialize registerBuiltinAttribute {
  name := `well_defined
  descr := "records the conditions under which a declaration produces meaningful values, and \
    checks that it is well defined assuming them"
  -- After compilation, so that the unfolding equation of the value can be generated.
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    -- `"well_defined" binderIdent* (wellDefinedIf)? (wellDefinedBy)?`, where `wellDefinedBy` is
    -- `"by" tacticSeq` (inside a `byTactic` node)
    let names := stx[1].getArgs
    let conds? := stx[2].getOptional?.map (wellDefinedCondsTerms ·[1])
    let tac? := stx[3].getOptional?.map (⟨·[0][1]⟩)
    addWellDefined decl names conds? tac? kind
}

end WellDefined
