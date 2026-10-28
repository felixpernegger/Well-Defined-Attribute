import WellDefinedOld
import Mathlib

/-!
# Playground: the well-definedness library by example

Run `lake env lean Playground.lean` or open it in the editor and read the infoview.

1. Patterns: `declare_well_defined … if …`
2. Inspecting conditions: `#well_defined`, `#well_defined_at`, `well_defined%`
3. The attribute: `@[well_defined]`, `@[well_defined if …]`, argument names
4. Inferring conditions: `@[well_defined for body]`, `declare_well_defined … for body`
5. Simplifying conditions: `well_defined_iff`
6. Certifying statements: `prove_well_defined`, `@[prove_well_defined]`
7. What the checker understands: `∧`, `∨`, `if`, `match`, `∘`, functions as arguments, `DefinedAt`
8. Proving obligations: the discharger, manual proofs, `wd_unfold`
9. Options
-/

set_option linter.unusedVariables false
set_option linter.style.longLine false

open WellDefined

/-! ## 1. Patterns: `declare_well_defined (xs) : pattern if [conditions]`

A pattern says where a (Mathlib/core) function is well defined, i.e. where it does not return a
junk value. Typical examples: division and subtraction on `ℕ`. -/

declare_well_defined (a b : ℕ) : a / b if [b ≠ 0]

-- A single condition does not need brackets.
declare_well_defined (a b : ℕ) : a - b if b ≤ a

-- Patterns may be generic: one declaration covers every division ring (`ℚ`, `ℝ`, `ℂ`, fields …).
declare_well_defined {α : Type*} [DivisionRing α] (a b : α) : a / b if b ≠ 0

-- Any function application can be a pattern.
declare_well_defined (x : ℝ) : Real.log x if 0 < x

-- Patterns are matched through instances: a pattern on `Nat.mod` also covers `a % b`
-- (`a % b` ~> `Mod.mod a b` ~> `Nat.mod a b`).
declare_well_defined (x y : ℕ) : Nat.mod x y if y ≠ 0

-- `local` (and `scoped`) patterns, as for attributes. Here also: the most specific pattern wins
-- (the type `ℕ` is more specific than the type variable `α`).
section
local declare_well_defined {α : Type} [HPow α ℕ α] [OfNat α 0] (a : α) (n : ℕ) : a ^ n if a ≠ 0
local declare_well_defined (a n : ℕ) : a ^ n if 0 < a

variable (n k : ℕ) (m : ℤ)
#well_defined_at n ^ k   -- `0 < n`
#well_defined_at m ^ k   -- `m ≠ 0`
end

-- Outside the section the local patterns are gone.
#well_defined_at (2 : ℕ) ^ 3

-- Equally specific patterns are combined, with a warning if the conditions differ.
def myId (n : ℕ) : ℕ := n
declare_well_defined (n : ℕ) : myId n if n ≠ 0
declare_well_defined (n : ℕ) : myId n if n < 10
#well_defined myId

/-! ## 2. Inspecting conditions -/

section
variable (n : ℕ) (x y : ℝ) (q : ℚ) (m k : ℤ)

-- `#well_defined_at e`: the conditions of a term (its head symbol) and the pattern used.
#well_defined_at (10 : ℕ) / 3
#well_defined_at x / y        -- the generic `DivisionRing` pattern
#well_defined_at q / 2
#well_defined_at Real.log (x ^ 2 + 1)
#well_defined_at n - 1
#well_defined_at n % 2        -- after unfolding to `Nat.mod n 2`

-- No pattern matches: `ℤ` is not a division ring, and `-` on `ℝ` has no conditions.
#well_defined_at m / k
#well_defined_at x - y
end

-- `well_defined% e` is the proposition that `e` is well defined; use it in your own statements.
example : well_defined% ((6 : ℕ) / 3) := by decide
example (b : ℕ) (h : well_defined% (10 / b)) : 0 < b := Nat.pos_of_ne_zero h

/-! ## 3. The attribute `@[well_defined …]` (for definitions of the current file)

`@[well_defined if [c₁, …]]` is the same as a `declare_well_defined` pattern for the definition
applied to all its arguments. -/

-- Conditions: uses of `safeDiv a b` have to establish `b ≠ 0`.
@[well_defined if b ≠ 0]
def safeDiv (a b : ℕ) : ℕ := a / b

#well_defined safeDiv

-- Several conditions; a condition may use the previous ones (`a - b` needs `b ≤ a`).
@[well_defined if [b ≤ a, 0 < a - b]]
def gap (a b : ℕ) : ℕ := a - b

#well_defined gap

-- `@[well_defined]` without conditions: reviewed and always well defined.
@[well_defined]
def double (n : ℕ) : ℕ := 2 * n

#well_defined double

-- Untagged definitions are also treated as always well defined (only their arguments are
-- checked at uses), but `#well_defined` says that nothing is known.
def triple (n : ℕ) : ℕ := 3 * n

#well_defined triple

-- Point-free definitions: name the explicit arguments (`_` skips one; it stays inaccessible).
@[well_defined n if n ≠ 0]
def recip : ℕ → ℚ := fun n => 1 / n

@[well_defined _ d if d ≠ 0]
def divBy : ℕ → ℕ → ℕ := Nat.div

#well_defined recip
#well_defined divBy

-- `local` attributes work as usual.
section
@[local well_defined if n ≠ 0]
def localOnly (n : ℕ) : ℕ := n
#well_defined localOnly
end
#well_defined localOnly

-- For definitions of other modules, use `declare_well_defined` (the attribute gives an error):
-- `attribute [well_defined if n ≠ 0] Nat.succ` fails.

-- `declare_well_defined` also takes section variables (only those occurring are used).
section
variable (k : ℕ)
declare_well_defined : triple k if k < 1000
end

#well_defined triple

/-! ## 4. Inferring conditions: `@[well_defined for body]`

The definition is well defined exactly where its parameters' types, its result type and its body
are. These obligations become a predicate `foo.WellDefinedAt`, which uses have to establish. -/

@[well_defined for body]
def avg (a b : ℕ) : ℕ := (a + b) / 2 + a / b

#well_defined avg

-- Callers refer to the predicates (no blowup when definitions are stacked).
@[well_defined for body]
def avg2 (a b : ℕ) : ℕ := avg a b + avg b a

#well_defined avg2

-- `if`-guards are taken into account.
@[well_defined for body]
def guardedDiv (a b : ℕ) : ℕ := if b = 0 then 0 else a / b

#well_defined guardedDiv

-- `for body if [c]`: explicit conditions, which the body may assume.
@[well_defined for body if [b ≠ 0, b ≤ a]]
def subDiv (a b : ℕ) : ℕ := (a - b) / b

#well_defined subDiv

-- For definitions of other modules: `declare_well_defined … for body`
-- (`Nat.lcm m n = m * n / Nat.gcd m n` in core).
declare_well_defined (m n : ℕ) : Nat.lcm m n for body

#well_defined Nat.lcm

-- Recursive definitions are rejected (state their conditions explicitly instead):
-- `@[well_defined for body] def r : ℕ → ℕ | 0 => 0 | k + 1 => 10 / k + r k` fails.

/-! ## 5. Simplifying conditions: `well_defined_iff (xs) : f xs if [d] [:= proof]`

Proves `f.WellDefinedAt xs ↔ d` (or, for explicit conditions, `conditions ↔ d`) and from then on
uses `d`. Without a proof, `intros; (try wd_unfold); grind` is tried. -/

well_defined_iff (a b : ℕ) : avg a b if b ≠ 0          -- proven by `grind`

#well_defined avg
#check avg.wellDefinedAt_iff

-- `if []`: always well defined.
well_defined_iff (a b : ℕ) : guardedDiv a b if []

#well_defined guardedDiv

-- The explicit conditions of `subDiv` cover its body.
well_defined_iff (a b : ℕ) : subDiv a b if [b ≠ 0, b ≤ a]

#well_defined subDiv

-- With an explicit proof.
well_defined_iff (m n : ℕ) : Nat.lcm m n if m ≠ 0 ∨ n ≠ 0 := by
  intro m n
  unfold Nat.lcm.WellDefinedAt
  simp [Nat.gcd_eq_zero_iff]
  omega

#well_defined Nat.lcm

-- `avg2` now refers to the simplified conditions of `avg`.
#well_defined avg2
well_defined_iff (a b : ℕ) : avg2 a b if [a ≠ 0, b ≠ 0]
#well_defined avg2

-- Only true equivalences are accepted (`b ≠ 0` is not the same as `1 < b`).
/--
error: could not prove the equivalence automatically
  ∀ (a b : ℕ), b ≠ 0 ↔ 1 < b
provide a proof with `well_defined_iff … if … := proof`
-/
#guard_msgs in
well_defined_iff (a b : ℕ) : safeDiv a b if 1 < b

/-! ## 6. Certifying statements: `prove_well_defined c [by tac]`

Checks that the statement (or definition) `c` avoids junk values:
* the types of the parameters and the result type, left to right: each may only assume the
  hypotheses before it (and guards like `∧`, `→`, `if` inside it);
* for a definition: its own conditions, and its value assuming them.

On success, it adds the certificate `c.well_defined`. -/

theorem div_mul_le (a b : ℕ) (hb : b ≠ 0) : a / b * b ≤ a := Nat.div_mul_le_self a b

prove_well_defined div_mul_le

#check div_mul_le.well_defined
#well_defined_status div_mul_le

-- Junk is found: here `b = 0` is allowed.
theorem div_mul_le' (a b : ℕ) : a / b * b ≤ a := Nat.div_mul_le_self a b

#well_defined_obligations div_mul_le'

/--
error: could not prove that 'div_mul_le'' is well defined, unsolved obligations:
b : ℕ
⊢ b ≠ 0
-/
#guard_msgs in
prove_well_defined div_mul_le'

-- The order of hypotheses matters: a hypothesis may only use the earlier ones.
theorem badOrder (a b : ℕ) (h : a / b = 1) (hb : b ≠ 0) : True := trivial

#well_defined_obligations badOrder

-- Uses of tagged definitions have to establish their conditions.
theorem avg_le (a b : ℕ) (hb : 0 < b) : avg a b ≤ 2 * a + b := by
  unfold avg; have := Nat.div_le_self (a + b) 2; have := Nat.div_le_self a b; omega

prove_well_defined avg_le

/-! Conjectures stated as definitions `def X : Prop := …`: `prove_well_defined` checks the value
(the statement). The convention used in `WellDefinedConjectures`: `@[well_defined for body]`, then
`well_defined_iff : X if []` (proving that the statement has no junk), then `prove_well_defined`. -/

-- Is every number `n > 1` the sum of `n / 2` and `n - n / 2`? (A silly "conjecture".)
@[well_defined for body]
def silly : Prop := ∀ n : ℕ, 1 < n → n = n / 2 + (n - n / 2)

#well_defined_obligations silly

well_defined_iff : silly if []

prove_well_defined silly

-- The attribute form `@[prove_well_defined]`.
@[prove_well_defined]
theorem log_pos' (x : ℝ) (hx : 1 < x) : 0 < Real.log x := Real.log_pos hx

-- Definitions: the value may assume the definition's conditions.
@[well_defined if b ≠ 0, prove_well_defined]
def safeDiv2 (a b : ℕ) : ℕ := a / b

-- Certificates become out of date when the patterns change.
theorem mod_one' (a : ℕ) : a % 1 = 0 := Nat.mod_one a

prove_well_defined mod_one'
#well_defined_status mod_one'

section
local declare_well_defined (a b : ℕ) : a % b if b ≠ 1   -- a (silly) new pattern for `%`
#well_defined_status mod_one'
end

/-! ## 7. What the checker understands -/

-- `∧`: the right side may assume the left one. `∨`: the right side may assume the left is false.
def and_ok (a b : ℕ) : Prop := b ≠ 0 ∧ a / b ≤ a
def or_ok (a b : ℕ) : Prop := b = 0 ∨ a / b ≤ a
def or_bad (a b : ℕ) : Prop := a / b ≤ a ∨ b = 0
#well_defined_obligations and_ok
#well_defined_obligations or_ok
#well_defined_obligations or_bad

-- `if` / `dite` / `bif`: each branch knows its condition.
def ite_ok (a b : ℕ) : ℕ := if h : b = 0 then 0 else a / b
#well_defined_obligations ite_ok

-- `match`: each alternative knows its pattern.
def match_ok (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => 10 / n
#well_defined_obligations match_ok

-- Recursive calls are checked against the definition's own conditions.
@[well_defined if b ≠ 0]
def sumDivs (n b : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => k / b + sumDivs k b
prove_well_defined sumDivs

-- Untagged definitions count as total: only their arguments are checked ...
def junky (x : ℕ) : ℕ := 10 / x
theorem uses_junky (x : ℕ) : junky x ≤ 10 := Nat.div_le_self _ _
#well_defined_obligations uses_junky   -- nothing
-- ... but their own body can be checked separately.
#well_defined_obligations junky

-- Functions passed as arguments must be well defined everywhere (they are eta-expanded) ...
theorem map_bad (l : List ℕ) : (l.map (10 / ·)).length = l.length := List.length_map ..
#well_defined_obligations map_bad

-- ... unless the pattern of the consumer says where it needs them, with `DefinedAt f x`.
declare_well_defined {α β : Type} (f : α → β) (l : List α) : l.map f if ∀ x ∈ l, DefinedAt f x

theorem map_ok : ([1, 2].map (10 / ·)).length = 2 := rfl
#well_defined_obligations map_ok

-- Applied compositions are checked pointwise.
theorem comp_ok (b : ℕ) (hb : b ≠ 0) : ((· / b) ∘ (· + 1)) 3 = 4 / b := rfl
prove_well_defined comp_ok

-- The conditions themselves have to be well defined (each may assume the previous ones).
@[well_defined if [0 < 10 / d]]
def badCond (d : ℕ) : ℕ := d
theorem uses_badCond (d : ℕ) : badCond d = d := rfl
#well_defined_obligations uses_badCond

-- Types are checked too: a dependent type must not use junk.
@[well_defined if n ≠ 0]
def dep (n : ℕ) : Fin (10 / n + 1) := 0
#well_defined_obligations dep

/-! ## 8. Proving obligations

By default the discharger `wd_discharger` (`grind`, also after `wd_unfold`) is tried on every
obligation; the rest can be proven by hand, in the order listed by `#well_defined_obligations`. -/

def Good (b : ℕ) : Prop := b ≠ 0

theorem good_div (a b : ℕ) (h : Good b) : a / b ≤ a := Nat.div_le_self _ _

#well_defined_obligations good_div
prove_well_defined good_div by exact h

-- Switch the discharger off to prove everything manually.
theorem two_obls (a b c : ℕ) (hb : b ≠ 0) (hc : c ≤ a) : a / b + (a - c) ≤ 2 * a := by
  have := Nat.div_le_self a b; omega

set_option well_defined.autoDischarge false in
#well_defined_obligations two_obls      -- `·`: not attempted

set_option well_defined.autoDischarge false in
prove_well_defined two_obls by
  · exact hb
  · exact hc

-- `wd_unfold` unfolds the generated predicates `foo.WellDefinedAt`.
@[well_defined for body]
def half (n : ℕ) : ℕ := n / 2 + n / (n + 1)

example (n : ℕ) : half.WellDefinedAt n := by
  wd_unfold
  omega

-- The discharger can be extended with `macro_rules` (alternatives are tried in turn).
def Pos (n : ℕ) : Prop := 0 < n
theorem pos_div (a b : ℕ) (h : Pos b) : a / b ≤ a := Nat.div_le_self _ _

#well_defined_obligations pos_div                  -- ✗: `grind` does not unfold `Pos`
macro_rules | `(tactic| wd_discharger) => `(tactic| (unfold Pos at *; omega))
#well_defined_obligations pos_div                  -- ✓
prove_well_defined pos_div

/-! ## 9. Options -/

-- `well_defined.checkValues false`: only the parameters and the type are checked, not the value.
def conj : Prop := ∀ n : ℕ, 10 / n = 2
set_option well_defined.checkValues false in
#well_defined_obligations conj
#well_defined_obligations conj

-- `well_defined.pruneContext false`: keep unrelated binders and hypotheses.
theorem prune (a b c : ℕ) (hc : c = 1) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _
#well_defined_obligations prune
set_option well_defined.pruneContext false in
#well_defined_obligations prune

-- `well_defined.forBodyAutoDischarge true`: `for body` drops the obligations the discharger
-- proves (off by default, so that the predicate is exactly what the code shows).
set_option well_defined.forBodyAutoDischarge true in
@[well_defined for body]
def half' (n : ℕ) : ℕ := n / 2 + n / (n + 1)
#well_defined half
#well_defined half'

-- `well_defined.unfoldDepth` (how deep `wd_unfold` unfolds, default 8) and
-- `well_defined.maxConditionDepth` (how deeply conditions of conditions are checked, default 8)
-- are rarely needed.
