# Audit of `WellDefined` (core library + conjecture tags)

Scope: `WellDefined/{Pattern,Attribute,Resolve,Statement}.lean`. The tests were read for intended behavior, and `WellDefinedConjectures/` only for tag misuse.

**How findings were checked.** "Verified" means I ran a reproducer and saw the failure. Reproducers were scratch files outside the repo, run with `lake env lean` from the repo root: 7 core-only runs, 3 small-Mathlib runs (never in parallel), and one multi-module test compiled with `lean -o` into a scratch directory. All scratch files have been deleted.

**Build state.** I did **not** run `lake build`. The `WellDefined` oleans were newer than their sources, so no rebuild was needed.

---

## 1. Summary

| ID | Sev | Category | Location | Summary | Status |
|----|-----|----------|----------|---------|--------|
| F1 | high | soundness | `Statement.lean:468-498`, `Resolve.lean:272-285` | An unsound `well_defined_iff` (e.g. `:= sorry`) changes conditions everywhere, and certificates don't depend on the lemma: the certificate is sorry-free but proves nothing | Verified |
| F2 | high | soundness | `Statement.lean:489-498`, `Resolve.lean:278-280` | `well_defined_iff` with collapsed universe levels (`{α β : Type u}` for `pred.{u,v}`) is applied at *all* levels, which produces ill-typed conditions | Verified |
| F3 | high | soundness | `Statement.lean:405` | `for body` on mutually recursive defs passes the recursion check and ignores the partner's conditions, so `fa` is reported "always well defined" although `fa 2 = 10 / 0 + …` | Verified |
| F4 | high | wrong tag | `MathlibTags.lean:45-46` | `Nat.nth p n if n ≤ encard …` is off by one (must be `<`), so junk indices pass | Verified |
| F5 | medium | soundness | `Statement.lean:402-430` | `foo.WellDefinedAt` is a snapshot of the patterns visible at generation time: patterns declared later, or visible only locally/scoped, are silently missing or baked in globally, and nothing flags this as stale | Verified |
| F6 | medium | soundness | `Statement.lean:385-394, 412-415` | Discharger proofs are discarded in `bodyConditions`, and `discharge` never checks for `sorry`. A `wd_discharger` extension that uses `sorry` silently erases obligations | Verified |
| F7 | medium | performance | `Statement.lean:214-216` | `let` is handled by substitution, so nested `let`s make collection exponential (n=16: 7 s, n=18: 28 s) | Verified |
| F8 | medium | bug | `Pattern.lean:216-235` | A full-application pattern `f n k` silently shadows the conditions of a partial pattern `f n` | Verified |
| F9 | medium | bug | `Attribute.lean:104-116`, `Statement.lean:417-429` | `local`/`scoped` `for body` creates a global `WellDefinedAt` and a global pred entry. After the scope, the decl has no conditions and cannot be re-declared | Verified |
| F10 | medium | bug | `Pattern.lean:119-126, 191-202` | A universe level that occurs only in a condition makes the pattern silently never match | Verified |
| F11 | medium | wrong tag | `MathlibTags.lean:27` | `Nat.minFac n if n ≠ 0`: the junk value is at `n = 1` (`minFac 1 = 1`), not at `0` | Verified |
| F12 | medium | wrong tag | `MathlibTags.lean:34-38` | The `sSup`/`sInf` tags cover neither `ℝ` nor `⨆`/`⨅` (`iSup`/`iInf`), so Erdős 1203's `⨆ k, …` on `ℝ` is unchecked | Verified |
| F13 | medium | misuse | `Erdos.lean:198` | `@[well_defined]` on `IsIrrationalitySequence` hides an unprovable `Summable` obligation | Verified |
| F14 | low | bug | `Statement.lean:446-451, 465` | `well_defined_iff` conditions that mention a section variable absent from the pattern cause a raw kernel "free variables" error | Verified |
| F15 | low | bug | `Attribute.lean:178-183` | `isMarkedAlwaysWellDefined` is `true` despite another pattern with conditions, and is also `true` for diagonal patterns (`add2 a a`) | Verified |
| F16 | low | bug | `Statement.lean:572-574` | `#well_defined_status` reports "obligations have changed" if `pruneContext` differed at proof time | Verified |
| F17 | low | bug | `Statement.lean:91-92, 476` | `wd_unfold` and the default `well_defined_iff` proof resolve pred names via `mkIdent`, which can be shadowed by the current namespace | Verified |
| F18 | low | bug/design | ext registration | Conflicting conditions from sibling modules combine without a warning. Sibling `for body` (and likewise iff/certificates) makes importing both modules fail | Verified |
| F19 | low | bug | `Resolve.lean:327-339` | `#well_defined` names arguments by *pattern binder order*, not by argument position | Verified |
| F20 | low | incompleteness | `Statement.lean:238-304` | Overlapping `match` arms and `bif`/`cond` get no assumption, which causes false obligations | Verified |
| F21 | low | debt | several | Duplicated binder/section-variable logic, `stx[i]` indexing, magic fuels, misleading messages, linear scans, stale `Field.olean` | Suspected (reading) |

---

## 2. Findings

### F1 — Certificates don't depend on the `well_defined_iff` lemmas they rely on (high, soundness, Verified)

**What goes wrong.** `simplifyConditions` (`Resolve.lean:272`) replaces `pred xs` by the lemma's conditions whenever an `IffEntry` exists. From then on, every obligation, `h_wd` hypothesis and certificate is stated in terms of the simplified conditions. The certificate built in `proveWellDefinedCore` (`Statement.lean:538-546`) only contains the obligation proofs. It never references `foo.wellDefinedAt_iff`. So the soundness of the simplification never shows up in `#print axioms`.

The lemma itself is registered even if its proof uses `sorry`, which only produces a warning (`Statement.lean:496-498`).

**Reproducer**
```lean
import WellDefined
declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
@[well_defined for body] def kd (a b : Nat) : Nat := a / b
well_defined_iff (a b : Nat) : kd a b if True := sorry   -- warning: declaration uses `sorry`
theorem useKd : kd 1 0 = 0 := rfl
prove_well_defined useKd
#print axioms useKd.well_defined
#check useKd.well_defined
```
Actual:
```
'useKd.well_defined' depends on axioms: [propext, Classical.choice, Quot.sound]
useKd.well_defined : True
```
Expected: either the iff is rejected, or the certificate's axioms include `sorryAx`.

**Fix sketch**
1. Cheap: in `elabWellDefinedIff`, refuse to register when `pf.hasSorry` (or `hasSyntheticSorry`). Only warn if you want to keep experiments possible.
2. Proper: make simplification leave a trace.
   - `simplifyConditions` also returns the lemmas it used, as `Expr.const lemma us`.
   - `CollectState` accumulates them.
   - `proveWellDefinedCore` wraps the certificate value as `let _h₁ := lemma₁; … ; proof`.
   - The kernel checks the lemmas, and `#print axioms` sees them.
   - Better still, prove the *original* obligation `pred xs` from the simplified proof via `(lemma xs).mpr ⟨…⟩`. The certificate type then does not depend on the simplification at all.

**Trade-offs.** (2) changes the certificate term, but not its type, if you use the `let` trick.

**Confidence:** high.

---

### F2 — `well_defined_iff` with non-distinct universe levels (high, soundness, Verified)

**What goes wrong.** `elabWellDefinedIff` only checks that each level of `pred` in the pattern is *some* parameter (`Statement.lean:489-493`). If two of them are the same parameter, `IffEntry.levelParams = [u, u]`. `simplifyConditions` then checks only the *length* (`us.length == e.levelParams.length`). `instantiateLevelParams [u,u] [l₁,l₂]` maps `u ↦ l₁` and drops `l₂`.

This causes two problems:
- The lemma was only proven for `l₁ = l₂`, but it is applied at every pair of levels.
- A condition typed at the second universe becomes ill-typed.

**Reproducer**
```lean
universe u v
@[well_defined for body]
def pd {α : Type u} {β : Type v} (a : α) (b : β) (n d : Nat) : Nat := n / d
well_defined_iff {α β : Type u} (a : α) (b : β) (n d : Nat) : pd a b n d if [d ≠ 0, b = b] := by
  intro α β a b n d; unfold pd.WellDefinedAt; simp
#well_defined_at pd (1 : Nat) (Nat : Type) 3 0
-- + run_meta: Meta.check on each returned condition
```
Actual:
```
pd 1 Nat 3 0 is well defined if
  0 ≠ 0
  Nat = Nat
ILL-TYPED: Nat = Nat: Application type mismatch … expected to have type Type … in the application @Eq Type
```
Using such a condition in `prove_well_defined` fails at `addDecl` with a kernel error.

**Fix sketch.** Reject non-distinct levels:
```lean
let names := lvls.filterMap id
unless lvls.all Option.isSome && names.eraseDups.length == names.length do
  throwError "the universe levels of '{decl}' must be distinct variables"
```
A more general alternative stores the level *pattern* and, at use time, applies the entry only if the actual levels unify with it (`isLevelDefEq` under a new mctx depth).

**Confidence:** high.

---

### F3 — `for body` and mutual recursion (high, soundness, Verified)

**What goes wrong.** The recursion check `body.find? (·.isConstOf info.name)` (`Statement.lean:405`) only looks for the definition's own name. In a `mutual` block:
- The attributes run in order, so `fa`'s conditions are computed while `gb` is still untagged, and `gb`'s calls count as "always well defined".
- Neither body mentions itself, so the check passes for both.

**Reproducer**
```lean
declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
mutual
@[well_defined for body] def fa : Nat → Nat
  | 0 => 0
  | n+1 => gb n
@[well_defined for body] def gb : Nat → Nat
  | 0 => 0
  | n+1 => 10 / n + fa n
end
#well_defined fa
#well_defined gb
```
Actual:
```
fa a✝ is always well defined
gb a✝ is well defined if
  gb.WellDefinedAt a✝
where gb.WellDefinedAt a✝ unfolds to
  ∀ (n : Nat), a✝ = n.succ → n ≠ 0
```
But `fa 2 = gb 1 = 10 / 0 + fa 0`. Expected: an error for mutually recursive definitions.

**Fix sketch**
```lean
let block := match info with | .defnInfo d => d.all | _ => [info.name]
if block.any (fun n => (body.find? (·.isConstOf n)).isSome) then throwError …
```
Note: `DefinitionVal.all` lists the mutual block. Verify that structural and well-founded mutual recursion fill it on this toolchain. A fallback is to also check `body.getUsedConstants` for constants whose `all` contains `info.name`.

**Confidence:** high on the bug. Medium on `all` being populated in every compilation strategy.

---

### F4 — `Nat.nth` tag is off by one (high, wrong tag, Verified)

`MathlibTags.lean:45`: `Nat.nth p n if n ≤ Set.encard (Set.ofPred p)`.

Mathlib's `Nat.nth_of_card_le : (hf : (setOf p).Finite) → #hf.toFinset ≤ n → nth p n = 0` means index `n = card` is already junk. The reproducer, with small Mathlib imports, shows:
```
#well_defined_at Nat.nth (· = 3) 1
-- Nat.nth (fun x => x = 3) 1 is well defined if   ↑1 ≤ {x | x = 3}.encard
example : Nat.nth (· = 3) 1 = 0 := …                      -- proven (junk)
example : ((1:ℕ) : ℕ∞) ≤ Set.encard (Set.ofPred (· = 3)) := …   -- proven (condition holds)
```
**Fix.** `declare_well_defined (p : ℕ → Prop) (n : ℕ) : Nat.nth p n if (n : ℕ∞) < Set.encard (Set.ofPred p)`. This is also correct for infinite sets, since `encard = ⊤`.

This matters for Erdős 1099, where `h` uses `Nat.nth (· ∣ n) (i+1)` over `Fin (card - 1)`.

**Confidence:** high.

---

### F5 — Generated predicates are snapshots (medium, soundness, Verified)

**What goes wrong.** `bodyConditions` evaluates the body's obligations once, against the pattern set visible at that moment, and freezes them in the `foo.WellDefinedAt` definition. This has three consequences:
- **A pattern declared later is ignored for good.** If no obligations remain at generation time, the pattern is registered with *no* conditions, and `foo` even counts as `isMarkedAlwaysWellDefined`.
- **Scoped patterns leak.** A pattern that is only `local`/`scoped` at generation time is baked into a *global* declaration, and the conversely missing ones never come back.
- **Nothing reports staleness.** Certificates have `#well_defined_status`; predicates have nothing comparable.

**Reproducer**
```lean
@[well_defined for body] def early (a b : Nat) : Nat := a / b
declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
#well_defined early                 -- early a b is always well defined
theorem useEarly : early 1 0 = 0 := rfl
prove_well_defined useEarly         -- succeeds
```
**Fix options**
1. Record, per predicate, the heads of the constants whose patterns were consulted, or simply all heads in the body. In `addPattern`, warn when a new pattern's head occurs in the body of an existing generated predicate: "`foo.WellDefinedAt` was generated before this pattern and does not reflect it".
2. Add `#well_defined_status foo` support for predicates: recompute `bodyConditions` without adding a declaration and compare.
3. At minimum, document the ordering requirement in the `for body` docstrings.

**Trade-off.** Automatic regeneration is impossible because the predicate is a declaration.

**Confidence:** high.

---

### F6 — Discharged obligations are trusted without a check (medium, soundness/trust, Verified)

**What goes wrong.** `discharge` (`Statement.lean:385`) returns `true` whenever `wd_discharger` leaves no goals.
- In `bodyConditions` the resulting proof is **thrown away**, and the obligation is simply omitted from `foo.WellDefinedAt`.
- `#well_defined_obligations` marks it ✓.
- `sorry` is never checked.

`wd_discharger` is documented as extensible (`macro_rules`). One careless extension therefore erases obligations with no trace. In `prove_well_defined` the proof does go into the certificate; by reading, `addDecl` should then warn about `sorry`, but I didn't verify that.

**Reproducer**
```lean
declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
section
macro_rules | `(tactic| wd_discharger) => `(tactic| sorry)
@[well_defined for body] def sd (a b : Nat) : Nat := a / b
#well_defined sd          -- sd a b is always well defined   (no warning at all)
end
```
**Fix sketch.** In `discharge`, after success:
```lean
let pf ← instantiateMVars (.mvar goal)
if pf.hasSorry || pf.hasSyntheticSorry then s.restore; return false
```
For `bodyConditions`, optionally keep the proofs: emit a theorem `foo.WellDefinedAt_complete : ∀ xs, body-obligations ↔ foo.WellDefinedAt xs`, or at least `∀ xs, dropped-obligations`. The kernel then checks the dropped ones too.

**Trade-off.** One extra theorem per `for body`.

**Confidence:** high.

---

### F7 — `let` makes collection exponential (medium, performance, Verified)

**What goes wrong.** `collect (.letE _ _ v b _)` collects `v` and then `b.instantiate1 v` (`Statement.lean:214-216`), so `v` is re-traversed at every occurrence. Nested lets that reuse the previous one blow up as 2ⁿ. Expr sharing keeps memory flat, but `collect` walks a tree, not a DAG. Deduplicating obligations hides this in the output.

**Reproducer** (the generator was a Python script):
```lean
declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
def letblow (a b : Nat) : Nat :=
  let x1 := a / b
  let x2 := x1 + x1
  …
  let xN := x(N-1) + x(N-1)
  xN
set_option well_defined.autoDischarge false in
#well_defined_obligations letblow
```
Wall time including the ~4.5 s import: N=10: 4.9 s, N=14: 6.1 s, N=16: 11.9 s, N=18: 32.6 s (×4 per +2). The output is always one obligation.

The same happens for large shared subterms from unfolding or `instantiateMVars`, and it hits `prove_well_defined`, `for body` and `well_defined%` alike.

**Fix sketch** (either option works):
- (a) Memoize: keep `visited : Std.HashSet (Expr × Nat)` in `CollectState`, keyed by the subterm and `(← read).fvars.size`. The fvars array only grows along a path, so equal size means the same prefix; to be safe, use the last fvar's id. Revisiting the same subterm in the same context can add no new obligation because of deduplication.
- (b) Keep lets: `withLetDecl n t v fun x => collect (b.instantiate1 x)`, and push `x` onto `fvars`. `mkForallFVars` then turns let-fvars into `let x := v; …` in obligations. `relevantContext` must also follow `LocalDecl.value` dependencies.

(a) is smaller and also fixes the DAG case.

**Confidence:** high.

---

### F8 — Full-application patterns shadow partial ones (medium, bug, Verified)

**What goes wrong.** `patternConditionsAt?` sorts by specificity, then by number of uncovered arguments, and stops at the first `(specificity, extra)` class that matches (`Pattern.lean:220-228`).
- `f n` and `f n k` usually have the same specificity (one non-star key each), so `f n k` (extra = 0) wins.
- `f n`'s conditions are dropped, although they concern a *different subterm*: the partial application.
- The collector never queries `f n` on its own.

Adding a pattern in another module can therefore silently remove conditions.

**Reproducer**
```lean
def table (n : Nat) : Nat → Nat := fun k => k / (n + 1)
declare_well_defined (n : Nat) : table n if [n ≠ 0]
#well_defined_at table 0 5          -- … if 0 ≠ 0
declare_well_defined (n k : Nat) : table n k if [k < 10]
#well_defined_at table 0 5          -- … if 5 < 10      (0 ≠ 0 silently gone)
```
**Fix sketch.** Group the candidates by `extra` (that is, by prefix length). In each group, pick the most specific matching patterns as now, and take the union of the conditions of all groups. Conditions of `f a` then apply to `f a b` in addition to those of `f a b`. The docstring of `patternConditionsAt?` must be updated.

**Trade-off.** Someone who wrote `f n k` in order to *refine* `f n` loses that override. That seems rarer than accidental shadowing.

**Confidence:** high on the behavior. Whether it is intended is debatable, but it is undocumented outside the function's docstring and has no test.

---

### F9 — `local`/`scoped` `for body` (medium, bug, Verified)

**What goes wrong.** `addWellDefinedForBody` / `addWellDefined` pass `kind` only to `addPattern`. The predicate declaration and the `wellDefinedPredExt` entry are global.

**Reproducer**
```lean
def lb (a b : Nat) : Nat := a / b
section
local declare_well_defined (a b : Nat) : lb a b for body
#well_defined lb        -- … if lb.WellDefinedAt a b
end
#well_defined lb        -- lb a b is always well defined (no conditions are known)
-- isWellDefinedPred lb.WellDefinedAt = true
declare_well_defined (a b : Nat) : lb a b for body
-- error: cannot generate 'lb.WellDefinedAt': a declaration with this name already exists
```
**Fix sketch.** Either reject non-global kinds for `for body`, like `@[prove_well_defined]` does, or make `bodyConditions` reuse an existing predicate. If `wellDefinedPred? env decl = some pred`, return `#[pred xs]` without re-generating; `addPattern` then registers the pattern with the requested kind. The second option also enables `scoped` use per namespace.

**Confidence:** high.

---

### F10 — Levels that occur only in conditions (medium, bug, Verified)

**What goes wrong.** `mkPatternEntry` turns level mvars into parameters in both the pattern and the conditions, and collects `levelParams` from both (`Pattern.lean:119-126`). In `match?` (`Pattern.lean:191-202`), a level parameter that occurs only in a condition is never assigned by `isDefEq`. `cs.any (·.hasMVar)` then fires (`hasMVar` includes level mvars), and the pattern returns `none`, every time and without any message.

**Reproducer**
```lean
def lv (n : Nat) : Nat := n
declare_well_defined (n : Nat) : lv n if [n ≠ 0, Nonempty PUnit]
#well_defined_at lv 3     -- no well-definedness conditions are known for lv 3
```
The same applies to `@[well_defined if [...]]` with a condition like `Nonempty (ULift.{w} Nat)`.

**Fix sketch.** In `mkPatternEntry`:
```lean
let patLvls := (collectLevelParams {} pattern).params
for c in conds do
  for l in (collectLevelParams {} c).params do
    unless patLvls.contains l do
      throwErrorAt ref "the universe level '{l}' of a condition is not determined by the pattern"
```
Alternatively, default unassigned level mvars in `match?` to `levelZero`. That is less principled.

**Confidence:** high.

---

### F11 — `Nat.minFac` tag (medium, wrong tag, Verified against Mathlib)

`MathlibTags.lean:27`: `Nat.minFac n if [n ≠ 0]`.

Mathlib has `minFac_zero : minFac 0 = 2`. That value is a genuine prime divisor of 0. It also has `minFac_one : minFac 1 = 1`, which is not prime, and `minFac_prime : n ≠ 1 → (minFac n).Prime`. The reproducer shows `#well_defined_at Nat.minFac 1` giving `1 ≠ 0`, so the junk value is accepted.

**Fix.** Use `if n ≠ 1`, which is Mathlib's own hypothesis. The docstring in `Pattern.lean:163-165` uses `1 < n`; make the two consistent.

This affects OEIS.lean:385 (`Nat.minFac (∏ …)`).

**Confidence:** high on the facts. Excluding 0 as well is a matter of taste.

---

### F12 — `sSup`/`sInf` tags miss `ℝ` and `⨆`/`⨅` (medium, wrong tag, Verified)

The patterns are stated for `[ConditionallyCompleteLinearOrderBot α]`, and the head is `sSup`. Two consequences:
- `ℝ` isn't an instance, so `sSup (Set.Ioo (0:ℝ) 1)` gets no conditions.
- `⨆ k, f k` elaborates to `iSup f`, a separate head that is not an instance projection, so it is never unfolded to `sSup`.

The reproducer (small Mathlib imports) shows:
```
#well_defined_at ⨆ k : ℕ, k          -- no well-definedness conditions are known
#well_defined_at sSup (Set.Ioo (0 : ℝ) 1)  -- none
#well_defined_at ⨆ k : ℕ, (k : ℝ)    -- none
```
Erdős 1203's `F n = ⨆ k : ℕ, ω (n+k) * …` in `ℝ` is precisely a case where unboundedness yields the junk value 0.

**Fix sketch**
```lean
declare_well_defined [ConditionallyCompleteLattice α] (s : Set α) : sSup s if [s.Nonempty, BddAbove s]
declare_well_defined {ι : Sort*} [ConditionallyCompleteLattice α] (f : ι → α) : iSup f
  if [Nonempty ι, BddAbove (Set.range f)]
```
Add the duals for `sInf`/`iInf`, and keep the `…OrderBot` versions if you want to relax `Nonempty` for `sSup` there, since `sSup ∅ = ⊥` is arguably meaningful. Note that `BddBelow s` is always true in an `OrderBot`, so it is redundant in the current `sInf` tag.

**Confidence:** high.

---

### F13 — `@[well_defined]` on `IsIrrationalitySequence` hides an obligation (medium, misuse, Verified)

`Erdos.lean:198` marks the definition as reviewed and always well defined. With the `MathlibTags` patterns for `/` and `tsum`, its body has:
```
· ∀ a b, BddAbove … → BddBelow … → 0 ∉ range (a + b) → 0 ∉ range b →
    Summable fun n => 1 / (↑↑(a n) + ↑(b n))
```
This is false for `a = id`. The sum is then the junk value `0`, and `Irrational 0` is false, so the definition silently becomes stronger. `erdos_264.parts.ii` therefore reports no obligations.

**Fix.** Remove the tag, or use `@[well_defined for body]`, or add `Summable …` as a hypothesis in the definition.

**Confidence:** high on the obligation. The mathematical intent is for the authors to judge.

---

### F14 — `well_defined_iff` with section variables in conditions (low, bug, Verified)

`usedSectionVars` is computed from the pattern and the binder types *before* the conditions are elaborated (`Statement.lean:451` vs `465`). Every other command either includes the conditions or has none.
```lean
@[well_defined for body] def kd2 (a b : Nat) : Nat := a / b
section
variable (k : Nat)
well_defined_iff (a b : Nat) : kd2 a b if b ≠ 0 ∧ k = k
end
-- error: (kernel) declaration has free variables 'kd2.wellDefinedAt_iff', expression: … _fvar.2797 = _fvar.2797
```
**Fix.** Elaborate the conditions first, pass them to `usedSectionVars`, and then check that every chosen variable occurs in the pattern. That check already exists in `mkPatternEntry`; reuse it and report "the variable 'k' does not occur in the pattern".

**Confidence:** high.

---

### F15 — `isMarkedAlwaysWellDefined` is too permissive (low, bug, Verified)

`ps.any (e.conds.isEmpty && all args are bvars)` (`Attribute.lean:180-182`) has two problems:
- It ignores other patterns that do have conditions (they still apply).
- It accepts non-linear patterns and patterns that cover fewer arguments.
```lean
@[well_defined] def mk (n : Nat) : Nat := n
declare_well_defined (n : Nat) : mk n if n ≠ 0      -- warning: … all of them apply
-- #well_defined mk: "mk n is well defined if n ≠ 0", but isMarkedAlwaysWellDefined mk = true
def add2 (a b : Nat) : Nat := a + b
declare_well_defined (a : Nat) : add2 a a if []
-- isMarkedAlwaysWellDefined add2 = true   (only the diagonal was reviewed)
```
**Fix.** Require `args.size = arity`, distinct bvars, *and* no visible pattern for `decl` with non-empty conditions. Equivalently, resolve `decl xs` and check `conds.isEmpty`.

**Confidence:** high. Nothing in the library uses it yet except the test.

---

### F16 — `#well_defined_status` depends on the current `pruneContext` (low, bug, Verified)
```lean
theorem p1 (a b c : Nat) (hc : c = 1) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _
set_option well_defined.pruneContext false in
prove_well_defined p1
#well_defined_status p1
-- warning: 'p1' was proven well defined by 'p1.well_defined', but its obligations have changed since
```
**Fix.** Store the `pruneContext` value in the `wellDefinedCertExt` entry (`Name × Name × Bool`) and recompute with it. Alternatively, compare modulo pruning by recomputing both ways.

**Confidence:** high.

---

### F17 — Name resolution in `wd_unfold` / the default iff proof (low, bug, Verified)

`mkIdent pred` goes through the name resolution of the current namespace.
```lean
namespace X
@[well_defined for body] def f (a b : Nat) : Nat := a / b
end X
namespace Y
def X.f.WellDefinedAt (a b : Nat) : Prop := False
theorem useF (a b : Nat) (h : b ≠ 0) : X.f a b ≥ 0 := Nat.zero_le _
#well_defined_obligations useF   -- ✗ … → _root_.X.f.WellDefinedAt a b   (unfolds Y.X.f.WellDefinedAt)
end Y
```
**Fix.** Use `mkCIdent pred` (the `_root_`-qualified form). Better, skip the syntax round-trip and call `Lean.Meta.unfoldTarget` / `unfoldLocalDecl` with the `Name` for each goal and hypothesis. Private names were checked and do work with `mkIdent`.

**Confidence:** high, but the scenario is contrived.

---

### F18 — Cross-module behavior (low, Verified with scratch modules)

The modules were `Base` (defines `kd`, `lb`, and the `/` pattern) plus:
- `A`: `a % b if [b ≠ 0]` and an iff for `kd`.
- `B`: `a % b if [a < 100]` and `lb … for body`.
- `B2`: `lb … for body`.

Results:
- **Importing `A` and `B`:** `7 % 3 is well defined if 3 ≠ 0; 7 < 100` by two patterns. The conflict is combined with *no warning*, because `addPattern` only warns at declaration time and neither module sees the other.
- **Importing `B` and `B2`:** `error: import WDX.B2 failed, environment already contains 'lb.WellDefinedAt' from WDX.B`. The same failure applies to two sibling `well_defined_iff`s (`kd.wellDefinedAt_iff`) or `prove_well_defined` runs on an imported decl (`foo.well_defined`). The docstring warns about this for `for body` only.

**Suggestions**
- Add a linter or command such as `#well_defined_conflicts` that lists heads with several equally specific patterns whose conditions differ.
- Document "one module per generated declaration" for iff and certificates too.
- Possibly give generated names a module-specific suffix. That is a trade-off against discoverability.

---

### F19 — `#well_defined` argument names (low, bug, Verified)

`Resolve.lean:327-339` zips the *lambda binder names* of the pattern with the decl's arguments positionally. For `fun n k ↦ vg k n`, which comes from a section variable `n` plus a binder `k`:
```
#well_defined vg     -- vg n k is well defined if n < 5     (user wrote: vg k n if k < 5)
```
The output is semantically right, but the names are swapped relative to the declaration.

**Fix.** For argument `i` of the pattern body, if it is `.bvar j`, use the binder name at index `names.size - 1 - j`.

Related cosmetic issue: match-defined functions print `a✝` (seen in F3). Consider defaulting inaccessible names to `x₁ …`.

---

### F20 — False obligations for overlapping `match` arms and `bif` (low, incompleteness, Verified)
```lean
def ov (n : Nat) : Nat := match n with | 0 => 0 | m => 10 / m
#well_defined_obligations ov      -- ✗ ∀ (n m : Nat), n = m → m ≠ 0
def cb (a b : Nat) : Nat := bif b == 0 then 0 else a / b
#well_defined_obligations cb      -- ✗ ∀ (b : Nat), b ≠ 0
```
This is not unsound, just too strict.

**Fix sketch**
- For `match`, use the splitter / `Match.MatchEqns` (`Lean.Meta.Match.getEquationsFor`), whose alternatives carry the overlap hypotheses `¬ n = 0`.
- For `cond`, add a case in `collectApp` for `cond c t e`: assume `c = true` for `t` and `c = false` for `e`.

---

### F21 — Technical debt (low, Suspected from reading)

**Binder and section-variable handling differs between the entry points**

| | `declare_well_defined … if` | `… for body` | `@[well_defined if]` | `@[well_defined for body]` | `well_defined_iff` |
|---|---|---|---|---|---|
| binders | `elabBinders` | `elabBinders`, but names only; types re-derived from `info.type` | `forallTelescope info.type` + `withArgNames` (explicit args only) | same | `elabBinders` |
| section vars from | pattern, conds, binder types | pattern, binder types | n/a | n/a | pattern, binder types (**not conds**: F14) |
| condition elaboration | inline `elabTermEnsuringType`; one mvar check in `mkPatternEntry` ("could not fully elaborate the pattern and its conditions") | – | `elabConditions` (per-condition message) | – | `elabConditions` |
| validation | `mkPatternEntry` occurrence check | ad-hoc "applied to all args as distinct fvars" | implicit | implicit | the same ad-hoc check, duplicated |
| `local`/`scoped` | yes | pattern only (F9) | yes | pattern only (F9) | no (always global) |
| syntax access | quotation | `stx[0]`, `stx[2]`, `stx[4]` | `stx[1]`, `stx[2]` + `getNumArgs` heuristics | same | quotation |

Bugs among these differences: F9, F10 (shared through `mkPatternEntry`) and F14. The rest is duplication.

Suggested extraction:
- **`elabPatternCommand bs pat (conds? : Option wellDefinedConds) : TermElabM (Array Expr × Expr × Array Expr)`.** It would do `elabBinders`, pattern and condition elaboration, `usedSectionVars` over everything, and the occurrence check.
- **`checkFullApplication decl p xs`.** It would replace the copies in `Attribute.lean:145-149` and `Statement.lean:461-464`.
- **One `renameFVars xs names` helper.** It would replace the three copies: `withArgNames`, `addWellDefinedForBody`, and `#well_defined`.

**Other debt**
- **Fragile syntax access.** `elabDeclareWellDefinedForBody` uses `stx[i]`, because `termBeforeFor` is a parser, not a syntax category. Declaring it with `syntax termBeforeFor := withForbidden("for", term)` (or similar) would allow a quotation match. The attribute's `stx[2]` / `inner.getNumArgs < 2` logic would also be clearer as a quotation match on named alternatives.
- **Magic constants that truncate silently:** `resolveWellDefined? (fuel := 8)`, `simplifyConditions (fuel := 16)`, `condDepth < 4`. None of them reports when it is exhausted. At minimum, add a `trace[well_defined]` or a warning. `simplifyConditions` recursion on circular iff entries can fan out as (#conds)^16 before the fuel runs out (not reproduced; it needs a provable circular iff).
- **Misleading message.** `prove_well_defined fake` when merely `fake.well_defined` exists says "'fake' has already been proven well defined" (`Statement.lean:517-518`; the test `Features.lean:53` encodes it). Say "a declaration named 'fake.well_defined' already exists".
- **Linear scans:**
  - `isWellDefinedPred` scans all predicates, once per constant, in `wd_unfold`. Keep a reverse `NameSet`.
  - `addObligation` deduplicates by scanning, which is quadratic in the number of obligations. Use a `HashSet Expr`.
  - `addEntry` uses `es.contains`, which is quadratic per head on import. Minor.
- **Wasted work.** `bodyConditions` checks `env.contains pred` only *after* discharging all obligations. Check first.
- **Swallowed errors.** `discharge` uses `catch _`, which hides errors in user `wd_discharger` extensions (e.g. elaboration errors in a `macro_rules` body). Consider logging under a trace option.
- **Dead abstraction.** `Source` has a single constructor.
- **Stale build output.** `.lake/build/lib/lean/WellDefined/Field.olean` has no source. `import WellDefined.Field` would silently load it. Run `lake clean` or delete it.
- **Leftovers in `MathlibTags.lean`:** stray `#check` commands, a `--think abt this` comment, and a `-- the docstring should be fixed` note.

---

## 3. Checked and found fine

- **Instance-projection unfolding.** `a / b` unfolds to `Nat.div`, and likewise `-` to `Nat.sub` and `%` to `Nat.mod`. The fallback to unfolding only happens when no pattern at the current head matches. Fuel prevents loops (tests plus reading).
- **Specificity with type keys vs. generic instance patterns.** The `HPow` test holds, and the ℕ-specific `/` pattern is tried before the `DivisionRing` one on ℕ, so there is no unnecessary `synthInstance?`.
- **Alpha-equivalent redeclaration** (`(x y : Nat) : x / y if [y ≠ 0]` after `(a b …)`) is deduplicated silently. Identical patterns imported from two modules are deduplicated on import.
- **Section variables in `declare_well_defined … if` / `for body`:** unused `{α} [Inhabited α]` are excluded, and instance binders that are used are included.
- **Private definitions** work with `wd_unfold` and the default `well_defined_iff` proof.
- **Heartbeats.** Discharging 40 obligations under `maxHeartbeats 1500` works; the budget doesn't accumulate in a harmful way.
- **Stacked `for body`** (the g0…g12 test) stays linear, as designed.
- **Context pruning** is a sound strengthening. Its closure is transitive over shared variables and type dependencies, and the local instances of dropped fvars are removed from the goal context.
- **Short-circuit rules** for `And`/`Or`/`ite`/`dite`, `Function.comp` with ≥ 6 arguments, the `match` discriminant equalities, and `Unit` alternatives (reading plus tests).
- **Certificate construction.** The `And.intro` chain has exactly the type `certificateType obls`, the result is checked for mvars, and it is kernel-checked via `addDecl` (reading).
- **`DefinedAt` expansion under binders** via `Meta.transform` (the `∀ᶠ y in 𝓝 s` test), and `definedAtFns` arity 4.
- **`well_defined%`** rejects mvars. `withoutErrToSorry` is applied in all commands.
- **Duplicate obligations** are merged modulo alpha (e.g. `∀ b, b ≠ 0 → b ≠ 0` and `∀ c, c ≠ 0 → c ≠ 0`). This is fine for certificates.

## 4. Open design questions

1. **Should ℕ/ℤ division require `b ∣ a`?** (`MathlibTags.lean:21,25`) Floor division is often the intended meaning (`n / 2`), and the tag makes every such use an unprovable obligation, including `n / d` under `∑ d ∈ n.divisors`, since `Finset.sum` gives no membership hypothesis.
2. **`Finset.sum`/`∏`/`Finset.filter` lambdas** are checked without `x ∈ s`. Consider adding tags like the `List.map` one: `s.sum f if [∀ x ∈ s, DefinedAt f x]`.
3. **`DefinedAt` delegation** skips the function argument entirely. With a vacuous condition, `[].map (safeDiv (10 / 0))` has no obligations. That is fine under lazy semantics, but it is worth stating in the docs.
4. **Equally specific patterns that differ only in instance classes** (`[DivisionRing α]` vs `[Field α]`) are combined, because DiscrTree keys ignore instances. Is that the intended "most specific"?
5. **Staleness is ignored.** `isProvenWellDefined` / `isMarkedAlwaysWellDefined` stay true when the certificate is out of date (F16, F5).
6. **`collectDecl` assumes only the patterns with ≤ arity arguments.** A pattern `table n k` for `def table (n) : Nat → Nat` is not assumed while checking the body (suspected; not reproduced).
7. **Conditions of conditions are checked only 4 levels deep,** silently.
8. **`attribute [local well_defined if …] Nat.succ` is rejected** ("current module only") although a local tag would be harmless. Should local/scoped be allowed for imported declarations?
9. **`Nat.Abundant n if n ≠ 0`** (`MathlibTags.lean:30`): `Abundant 0` is simply false, not junk. Is a condition appropriate on a predicate at all?

## 5. Test coverage gaps and suggested `#guard_msgs` tests

None of these behaviors has a test today: F1–F3, F5–F10, F14–F20, plus `let`, `dite`, `bif`, `mutual`, `Finset.sum`, cross-module duplicates, and `@[well_defined n for body]`. The tests below state the **expected behavior after the fixes**. Where the current output differs, it is given in the finding above.

```lean
-- F1: sorry-based iff must not yield a clean certificate
@[well_defined for body] def kd (a b : Nat) : Nat := a / b
/-- error: the proof of the equivalence uses `sorry`; the simplification is not registered -/
#guard_msgs in
well_defined_iff (a b : Nat) : kd a b if True := sorry

-- F2
universe u v
@[well_defined for body]
def pd {α : Type u} {β : Type v} (a : α) (b : β) (n d : Nat) : Nat := n / d
/-- error: the universe levels of 'pd' must be distinct variables -/
#guard_msgs in
well_defined_iff {α β : Type u} (a : α) (b : β) (n d : Nat) : pd a b n d if d ≠ 0

-- F3
/-- error: `well_defined for body` cannot be used for the recursive definition 'fa'; state its conditions explicitly -/
#guard_msgs in
mutual
@[well_defined for body] def fa : Nat → Nat | 0 => 0 | n+1 => gb n
@[well_defined for body] def gb : Nat → Nat | 0 => 0 | n+1 => 10 / n + fa n
end

-- F5 (with a warning-based fix)
@[well_defined for body] def early (a b : Nat) : Nat := a / b
/-- warning: 'early.WellDefinedAt' … was generated before this pattern … -/
#guard_msgs in
declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

-- F6
section
macro_rules | `(tactic| wd_discharger) => `(tactic| sorry)
@[well_defined for body] def sd (a b : Nat) : Nat := a / b
/-- info: sd a b is well defined if
  sd.WellDefinedAt a b
where sd.WellDefinedAt a b unfolds to
  b ≠ 0 -/
#guard_msgs in #well_defined sd
end

-- F7 (performance regression guard; must finish instantly)
def letblow (a b : Nat) : Nat :=
  let x1 := a / b; let x2 := x1 + x1; let x3 := x2 + x2; let x4 := x3 + x3
  let x5 := x4 + x4; let x6 := x5 + x5; let x7 := x6 + x6; let x8 := x7 + x7
  let x9 := x8 + x8; let x10 := x9 + x9; let x11 := x10 + x10; let x12 := x11 + x11
  let x13 := x12 + x12; let x14 := x13 + x13; let x15 := x14 + x14; let x16 := x15 + x15
  let x17 := x16 + x16; let x18 := x17 + x17; let x19 := x18 + x18; let x20 := x19 + x19
  x20
set_option maxHeartbeats 20000 in
set_option well_defined.autoDischarge false in
/-- info: well-definedness obligations of 'letblow':
  · ∀ (b : Nat), b ≠ 0 -/
#guard_msgs in #well_defined_obligations letblow

-- F8
def table (n : Nat) : Nat → Nat := fun k => k / (n + 1)
declare_well_defined (n : Nat) : table n if [n ≠ 0]
declare_well_defined (n k : Nat) : table n k if [k < 10]
/-- info: [0 ≠ 0, 5 < 10] -/
#guard_msgs in #wd_conds table 0 5

-- F9
def lb (a b : Nat) : Nat := a / b
/-- error: `for body` can only be used globally -/   -- or: works and is re-declarable
#guard_msgs in local declare_well_defined (a b : Nat) : lb a b for body

-- F10
def lv (n : Nat) : Nat := n
/-- error: the universe level 'u_1' of a condition is not determined by the pattern -/
#guard_msgs in declare_well_defined (n : Nat) : lv n if [n ≠ 0, Nonempty PUnit]

-- F14
@[well_defined for body] def kd2 (a b : Nat) : Nat := a / b
section
variable (k : Nat)
/-- error: the variable 'k' does not occur in the pattern
  kd2 a b -/
#guard_msgs in well_defined_iff (a b : Nat) : kd2 a b if b ≠ 0 ∧ k = k
end

-- F15
@[well_defined] def mk (n : Nat) : Nat := n
declare_well_defined (n : Nat) : mk n if n ≠ 0
run_meta if WellDefined.isMarkedAlwaysWellDefined (← Lean.getEnv) ``mk then throwError "mk"

-- F16
theorem p1 (a b c : Nat) (hc : c = 1) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _
set_option well_defined.pruneContext false in prove_well_defined p1
/-- info: 'p1' is proven well defined by 'p1.well_defined' -/
#guard_msgs in #well_defined_status p1

-- F19
def vg (a b : Nat) : Nat := a + b
section
variable (n : Nat)
declare_well_defined (k : Nat) : vg k n if k < 5
end
/-- info: vg k n is well defined if
  k < 5 -/
#guard_msgs in #well_defined vg

-- F20 / short-circuit coverage that currently exists but is untested
def dd (a b : Nat) : Nat := if h : b = 0 then 0 else a / b
prove_well_defined dd
def cb (a b : Nat) : Nat := bif b == 0 then 0 else a / b
prove_well_defined cb          -- after the `cond` rule
def ov (n : Nat) : Nat := match n with | 0 => 0 | m => 10 / m
prove_well_defined ov          -- after using overlap hypotheses
```
Cross-module duplicates (F18) need a test module pair, e.g. `WellDefinedTest/Modules/{A,B,AB}.lean`, with the expected combined output or a conflict warning.
