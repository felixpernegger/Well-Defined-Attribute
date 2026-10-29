module

public import WellDefined.Resolve

/-!
# Homes of well-definedness tags

Tags for Mathlib declarations are kept in `WellDefinedMathlib`, a mirror of Mathlib: the tags
that can first be stated in the module `Mathlib.M` live in the module
`WellDefinedMathlib.Mathlib.M`, which imports `Mathlib.M` and the mirrors of `Mathlib.M`'s
ancestors (see `scripts/mirror.py`). The vendored libraries (`FormalConjecturesForMathlib`,
`LiveLeanTriathlonSorry`) and the core libraries `Init` and `Std` are mirrored the same way
(`WellDefinedMathlib.Init.Data.List.Basic`, …). Tags that need declarations from outside these
libraries (`Lean`, Batteries, …) and otherwise only from core live in the module
`WellDefinedMathlib.Core`, which also imports every mirror of a core module.

This module is not imported by `WellDefined` (a change here would invalidate the whole mirror):
import `WellDefined.Mirror` to use `#well_defined_home`.

The *home* of a tag is a minimal module importing every module that declares a constant of its
pattern, its conditions or its binders' types; e.g. `a / b` for a `DivisionRing` belongs where
`DivisionRing` is declared. `#well_defined_home (xs) : p if [c₁, …]` prints it.
-/

public meta section

namespace WellDefined

open Lean Meta Elab Command

/-- The root of the mirror of Mathlib. -/
def mirrorRoot : Name := `WellDefinedMathlib

/-- The module of the mirror holding the tags of declarations from outside of the mirrored
libraries; it imports the mirrors of the core modules. -/
def mirrorCore : Name := mirrorRoot ++ `Core

/-- The libraries that are mirrored. -/
def mirroredRoots : List Name :=
  [`Mathlib, `FormalConjecturesForMathlib, `LiveLeanTriathlonSorry, `Init, `Std]

/-- The mirrored libraries of core, whose mirrors `WellDefinedMathlib.Core` imports. -/
def coreRoots : List Name := [`Init, `Std]

/-- The mirror of the module `mod`, e.g. `WellDefinedMathlib.Mathlib.Data.Nat.Defs`. -/
def mirrorOf (mod : Name) : Name := mirrorRoot ++ mod

/-- The module mirrored by `mod`, if `mod` is a mirror. -/
def mirroredModule? (mod : Name) : Option Name :=
  let m := mod.replacePrefix mirrorRoot .anonymous
  if mirrorRoot.isPrefixOf mod && mirroredRoots.contains m.getRoot then some m else none

/-- Whether `mod` belongs to this library or its mirror (and so is not a possible home). -/
def isLibraryModule (mod : Name) : Bool :=
  mod.getRoot == `WellDefined || mod.getRoot == mirrorRoot

/-- The modules of the constants `cs`. Constants declared by this library or in the current module
are replaced by the constants of their type and value. -/
partial def constantModules (env : Environment) (cs : Array Name) : NameSet := Id.run do
  let mut todo := cs.toList
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  while true do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let mod? := (env.getModuleIdxFor? c).map (env.header.moduleNames[·]!)
    match mod? with
    | some mod => if !isLibraryModule mod then mods := mods.insert mod; continue
    | none => pure ()
    let some info := (env.setExporting false).find? c | continue
    todo := info.type.getUsedConstants.toList ++
      (info.value?.map (·.getUsedConstants.toList)).getD [] ++ todo
  return mods

/-- The homes of a tag mentioning the constants `cs`: the mirrors of the minimal modules of the
mirrored libraries importing all modules of `cs`, or `[WellDefinedMathlib.Core]` if these are
outside the mirrored libraries (e.g. in `Lean` or Batteries) or in core. -/
def homeModules (env : Environment) (cs : Array Name) : Array Name := Id.run do
  let mods := constantModules env cs
  -- A tag of Batteries mentions `Init` (`List`, `Nat`), but no mirror of core imports Batteries,
  -- and a mirror of Mathlib that does cannot be imported by `Core`.
  let pureCore := !mods.isEmpty && mods.all (coreRoots.contains ·.getRoot)
  let beyondCore := mods.any fun m =>
    mirroredRoots.contains m.getRoot && !coreRoots.contains m.getRoot
  unless pureCore || beyondCore do return #[mirrorCore]
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let idx : Std.HashMap Name Nat := names.foldl (init := {}) fun m n => m.insert n m.size
  -- `importers[i]`: the modules importing the module `i` directly.
  let mut importers : Array (Array Nat) := .replicate names.size #[]
  for h : i in [0:data.size] do
    for imp in data[i].imports do
      if let some j := idx[imp.module]? then importers := importers.modify j (·.push i)
  -- `common[i]`: whether the module `i` imports all of `mods` (reflexively).
  let mut common : Array Bool := .replicate names.size true
  for mod in mods do
    let some i := idx[mod]? | continue
    let mut reached : Array Bool := .replicate names.size false
    let mut todo := #[i]
    while true do
      let some j := todo.back? | break
      todo := todo.pop
      if reached[j]! then continue
      reached := reached.set! j true
      todo := todo ++ importers[j]!
    common := common.mapIdx fun j b => b && reached[j]!
  let mut homes := #[]
  for h : i in [0:names.size] do
    if common[i]! && mirroredRoots.contains names[i].getRoot &&
        !(data[i]!.imports.any fun imp => (idx[imp.module]?.map (common[·]!)).getD false) then
      homes := homes.push (mirrorOf names[i])
  return homes

/-- Push the elements of `ys` not yet in `xs`. -/
def pushNew {α : Type} [BEq α] (xs ys : Array α) : Array α :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc.push y) xs

/-- The constants of the pattern and conditions of `entry` (including the binders' types). -/
def PatternEntry.constants (entry : PatternEntry) : Array Name :=
  (#[entry.pattern] ++ entry.conds).foldl (fun cs e => pushNew cs e.getUsedConstants) #[]

/-- The source file of the module `mod` in this repository, e.g.
`WellDefinedMathlib/Mathlib/Data/Nat/Defs.lean`. -/
def mirrorPath (mod : Name) : String :=
  "/".intercalate (mod.components.map (·.toString)) ++ ".lean"

/-- Elaborate the pattern `pat` with the conditions `conds` over the binders `bs` (and the section
variables occurring in them), as `declare_well_defined` does. -/
def elabPatternEntry (bs : Array Syntax) (pat : Term) (conds : TSyntax ``wellDefinedConds) :
    CommandElabM PatternEntry :=
  runTermElabM fun vars => Term.withoutErrToSorry <| Term.elabBinders bs fun xs => do
    let p ← Term.elabTerm pat none
    let cs ← (wellDefinedCondsTerms conds).mapM fun c =>
      Term.elabTermEnsuringType c (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let p ← instantiateMVars p
    let cs ← cs.mapM instantiateMVars
    let used ← usedSectionVars vars (#[p] ++ cs ++ (← xs.mapM (inferType ·)))
    mkPatternEntry (used ++ xs) p cs pat

/-- `#well_defined_home (x : α) … : p if [c₁, …]` prints the module of the mirror of Mathlib
where `declare_well_defined (x : α) … : p if [c₁, …]` belongs (see `WellDefined.Mirror`). -/
syntax (name := wellDefinedHome)
  "#well_defined_home" (ppSpace bracketedBinder)* " : " term " if " wellDefinedConds : command

@[command_elab wellDefinedHome, inherit_doc wellDefinedHome]
def elabWellDefinedHome : CommandElab := fun stx => do
  let `(#well_defined_home $bs* : $pat if $conds:wellDefinedConds) := stx
    | throwUnsupportedSyntax
  let entry ← elabPatternEntry bs pat conds
  let homes := homeModules (← getEnv) entry.constants
  logInfo m!"belongs in {.joinSep (homes.toList.map fun h => m!"'{h}'\n({mirrorPath h})") "\nor "}"

end WellDefined
