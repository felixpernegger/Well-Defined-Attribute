import WellDefinedOld.Resolve

/-!
# Homes of well-definedness tags

Tags for Mathlib declarations are kept in `WellDefinedOldMathlib`, a mirror of Mathlib: the tags
that can first be stated in the module `Mathlib.M` live in the module
`WellDefinedOldMathlib.Mathlib.M`, which imports `Mathlib.M` and the mirrors of `Mathlib.M`'s
ancestors (see `Archive/scripts/mirror.py`). The vendored `FormalConjecturesForMathlib` and the core
libraries `Init` and `Std` are mirrored the same way (`WellDefinedOldMathlib.Init.Data.List.Basic`,
…). Tags that need declarations from outside these libraries (`Lean`, Batteries, …) and otherwise
only from core live in the module `WellDefinedOldMathlib.Core`, which also imports every mirror of a
core module.

The *home* of a tag is a minimal module importing every module that declares a constant of its
pattern, its conditions or its binders' types; e.g. `a / b` for a `DivisionRing` belongs where
`DivisionRing` is declared. `#well_defined_home (xs) : p if [c₁, …]` prints it.
-/

namespace WellDefined

open Lean Meta Elab Command

/-- The root of the mirror of Mathlib. -/
def mirrorRoot : Name := `WellDefinedOldMathlib

/-- The module of the mirror holding the tags of declarations from outside of the mirrored
libraries; it imports the mirrors of the core modules. -/
def mirrorCore : Name := mirrorRoot ++ `Core

/-- The libraries that are mirrored. -/
def mirroredRoots : List Name := [`Mathlib, `FormalConjecturesForMathlib, `Init, `Std]

/-- The mirrored libraries of core, whose mirrors `WellDefinedOldMathlib.Core` imports. -/
def coreRoots : List Name := [`Init, `Std]

/-- The mirror of the module `mod`, e.g. `WellDefinedOldMathlib.Mathlib.Data.Nat.Defs`. -/
def mirrorOf (mod : Name) : Name := mirrorRoot ++ mod

/-- The module mirrored by `mod`, if `mod` is a mirror. -/
def mirroredModule? (mod : Name) : Option Name :=
  let m := mod.replacePrefix mirrorRoot .anonymous
  if mirrorRoot.isPrefixOf mod && mirroredRoots.contains m.getRoot then some m else none

/-- Whether `mod` belongs to this library or its mirror (and so is not a possible home). -/
def isLibraryModule (mod : Name) : Bool :=
  mod.getRoot == `WellDefinedOld || mod.getRoot == mirrorRoot

/-- The modules of the constants `cs`. Constants declared by this library or in the current module
(e.g. `foo.WellDefinedAt`) are replaced by the constants of their type and value. -/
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
    let some info := env.find? c | continue
    todo := info.type.getUsedConstants.toList ++
      (info.value?.map (·.getUsedConstants.toList)).getD [] ++ todo
  return mods

/-- The homes of a tag mentioning the constants `cs`: the mirrors of the minimal modules of the
mirrored libraries importing all modules of `cs`, or `[WellDefinedOldMathlib.Core]` if these are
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

/-- The constants of the pattern and conditions of `entry` (including the binders' types). -/
def PatternEntry.constants (entry : PatternEntry) : Array Name :=
  (#[entry.pattern] ++ entry.conds).foldl (fun cs e => pushNew cs e.getUsedConstants) #[]

/-- The source file of the module `mod` in this repository, e.g.
`Archive/WellDefinedOldMathlib/Mathlib/Data/Nat/Defs.lean`. -/
def mirrorPath (mod : Name) : String :=
  "Archive/" ++ "/".intercalate (mod.components.map (·.toString)) ++ ".lean"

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
