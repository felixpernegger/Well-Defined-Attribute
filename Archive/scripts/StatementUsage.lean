import Mathlib

/-!
# Statement usage for `mirror.py usage`

Counts, for each definition, how many theorems of a library of statements mention it, as a measure
of which junk values matter. `Archive/scripts/mirror.py usage ROOT` runs this file with `lake env
lean --stdin` inside a checkout of formal-conjectures, after inserting the imports of all its
modules of `FormalConjectures` (it cannot be run from this repository). The environment variables
are `WD_USAGE_ROOT` (the root of the statement library, `FormalConjectures`) and `WD_USAGE_OUT` (the
output file), and optionally `WD_USAGE_THEOREMS_OUT`, a file listing each theorem with the
definitions it mentions (`def` keys, separated by spaces), for counting the fully reviewed
statements.

A theorem mentions the constants of its statement and, transitively, those of the statement
library's own definitions it mentions (types and values), e.g. the Mathlib definitions used by
`Erdos123.f`. The output has one line `count<TAB>kind<TAB>key<TAB>module` per key, where `kind` is
* `def`: `key` is a definition (no instance) of `Init`, `Std`, `Batteries`, `Mathlib` or
  `FormalConjecturesForMathlib`, declared in `module`;
* `op`: `key` is an operation with its carrier, e.g. `HSub.hSub ℝ≥0∞` or `HPow.hPow ℝ ℕ` (`module`
  is `-`): such junk values are tagged where the instance's class lives, not where it is declared.
-/

namespace WellDefined.StatementUsage

open Lean Meta Elab Command

/-- Operations whose carrier types are recorded (`op` lines). -/
def opHeads : List Name := [``HDiv.hDiv, ``HSub.hSub, ``HPow.hPow, ``Inv.inv, ``HMod.hMod,
  ``SupSet.sSup, ``InfSet.sInf, ``iSup, ``iInf, ``tsum, ``tprod]

/-- The roots of the libraries whose definitions are counted (`def` lines). -/
def countedRoots : List Name := [`Init, `Std, `Batteries, `Mathlib, `FormalConjecturesForMathlib]

/-- The constants of `e` and its operations with their carrier types (as expressions). -/
partial def collect (e : Expr) : StateM (NameSet × Array (Name × Array Expr)) Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const n _ := f then
      modify fun (cs, ops) => (cs.insert n, ops)
      if opHeads.contains n && args.size > 1 then
        let carriers := if n == ``HPow.hPow then #[args[0]!, args[1]!] else #[args[0]!]
        modify fun (cs, ops) => (cs, ops.push (n, carriers))
    else
      collect f
    for a in args do collect a
  | .const n _ => modify fun (cs, ops) => (cs.insert n, ops)
  | .lam _ t b _ | .forallE _ t b _ => do collect t; collect b
  | .letE _ t v b _ => do collect t; collect v; collect b
  | .mdata _ b | .proj _ _ b => collect b
  | _ => pure ()

/-- Write the counts described in the module docstring. -/
def usageMain : MetaM Unit := do
  let env ← getEnv
  let some outFile ← IO.getEnv "WD_USAGE_OUT" | throwError "WD_USAGE_OUT is not set"
  let root := ((← IO.getEnv "WD_USAGE_ROOT").getD "FormalConjectures").toName
  let modOf (n : Name) : Name :=
    ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
  -- The keys each constant of the statement library mentions directly.
  let mut direct : Std.HashMap Name (NameSet × Std.HashSet String) := {}
  let mut theorems := #[]
  let mut pp : Std.HashMap Expr String := {}
  for (n, ci) in env.constants.map₁.toList do
    if (modOf n).getRoot != root || n.isInternalDetail then continue
    let e := match ci with
      | .defnInfo d => mkApp ci.type d.value
      | _ => ci.type
    let ((), cs, ops) := (collect e).run ({}, #[])
    let mut keys : Std.HashSet String := {}
    for (op, carriers) in ops do
      -- Carriers with bound variables (`α` of a polymorphic statement) are not recorded.
      if carriers.any (·.hasLooseBVars) then continue
      let mut strs := #[]
      for c in carriers do
        let s ← match pp[c]? with
          | some s => pure s
          | none => do
            let s := toString (← ppExpr c)
            pp := pp.insert c s
            pure s
        strs := strs.push s
      keys := keys.insert s!"{op} {" ".intercalate strs.toList}"
    direct := direct.insert n (cs, keys)
    if ci matches .thmInfo _ then theorems := theorems.push n
  let counted (c : Name) : Bool :=
    match env.find? c with
    | some (.defnInfo _) | some (.opaqueInfo _) =>
      countedRoots.contains (modOf c).getRoot && !isInstanceCore env c
    | _ => false
  let theoremsOut ← IO.getEnv "WD_USAGE_THEOREMS_OUT"
  let mut perTheorem := #[]
  let mut defs : Std.HashMap Name Nat := {}
  let mut ops : Std.HashMap String Nat := {}
  for t in theorems do
    -- The constants of the statement library reachable from `t`.
    let mut seen : NameSet := {}
    let mut todo := #[t]
    while h : todo.size > 0 do
      let c := todo.back
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      for d in ((direct[c]?).map (·.1)).getD {} do
        if direct.contains d && !seen.contains d then todo := todo.push d
    let mut cs : NameSet := {}
    let mut keys : Std.HashSet String := {}
    for c in seen do
      let some (cs', keys') := direct[c]? | continue
      cs := cs.append cs'
      keys := keys.insertMany keys'
    let found := cs.toArray.filter counted
    for c in found do defs := defs.insert c (defs.getD c 0 + 1)
    if theoremsOut.isSome then
      perTheorem := perTheorem.push s!"{t}\t{" ".intercalate (found.toList.map toString)}"
    for k in keys do ops := ops.insert k (ops.getD k 0 + 1)
  let mut lines := #[]
  for (c, k) in defs.toList do
    lines := lines.push (k, s!"{k}\tdef\t{c}\t{modOf c}")
  for (o, k) in ops.toList do
    lines := lines.push (k, s!"{k}\top\t{o}\t-")
  let sorted := lines.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  IO.FS.writeFile outFile <| "\n".intercalate
    (s!"# theorems of {root}: {theorems.size}" :: (sorted.map (·.2)).toList) ++ "\n"
  if let some file := theoremsOut then
    IO.FS.writeFile file ("\n".intercalate (perTheorem.qsort (· < ·)).toList ++ "\n")

end WellDefined.StatementUsage

set_option maxHeartbeats 0

run_meta WellDefined.StatementUsage.usageMain
