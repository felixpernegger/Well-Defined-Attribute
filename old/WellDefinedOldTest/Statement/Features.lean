import WellDefinedOld

/-! Tests for the `@[prove_well_defined]` attribute, the certificate registry, context pruning,
well-definedness of conditions, more kinds of tagged declarations, and pattern matching
(specificity, extra arguments, `local`/`scoped`). -/

set_option linter.unusedVariables false

open WellDefined

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

/-! ## The `@[prove_well_defined]` attribute -/

@[prove_well_defined]
theorem a1 (a b : Nat) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

/-- info: a1.well_defined (b : Nat) (h : b ≠ 0) : b ≠ 0 -/
#guard_msgs in
#check a1.well_defined

/--
error: could not prove that 'a2' is well defined, unsolved obligations:
b : Nat
⊢ b ≠ 0
-/
#guard_msgs in
@[prove_well_defined]
theorem a2 (a b : Nat) : a / b ≤ a := Nat.div_le_self _ _

@[prove_well_defined]
def d1 (a b : Nat) : Nat := if b = 0 then 0 else a / b

/-! ## Conjectures stated as `def X : Prop := …`

`prove_well_defined` also checks the value of a definition, i.e. here the statement. -/

def conjDiv : Prop := ∀ n : Nat, 10 / n = 2

/--
error: could not prove that 'conjDiv' is well defined, unsolved obligations:
n : Nat
⊢ n ≠ 0
-/
#guard_msgs in
prove_well_defined conjDiv

def conjDiv2 : Prop := ∀ n : Nat, n ≠ 0 → 10 / n = 2

prove_well_defined conjDiv2

theorem conjThm : ∀ n : Nat, n ≠ 0 → 10 / n ≤ 10 := fun _ _ => Nat.div_le_self _ _

prove_well_defined conjThm

-- `well_defined.checkValues false` only checks the parameters and the type.
def conjDiv3 : Prop := ∀ n : Nat, 10 / n = 3

set_option well_defined.checkValues false in
prove_well_defined conjDiv3

/-! ## Certificates -/

/-- info: 'a1' is proven well defined by 'a1.well_defined' -/
#guard_msgs in
#well_defined_status a1

/-- info: 'a2' has not been proven well defined -/
#guard_msgs in
#well_defined_status a2

-- A theorem that merely has the name of a certificate does not count.
theorem fake.well_defined : True := trivial
theorem fake : True := trivial

/-- info: 'fake' has not been proven well defined -/
#guard_msgs in
#well_defined_status fake

/--
error: cannot generate the certificate 'fake.well_defined': a declaration with this name already exists
-/
#guard_msgs in
prove_well_defined fake

-- Certificates become out of date when the obligations change, e.g. by a new pattern.
theorem s1 (a b : Nat) (h : b ≠ 0) : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero h)

prove_well_defined s1

/-- info: 's1' is proven well defined by 's1.well_defined' -/
#guard_msgs in
#well_defined_status s1

declare_well_defined (a b : Nat) : a % b if [b ≠ 0]

/-- warning: 's1' was proven well defined by 's1.well_defined', but its obligations have changed since -/
#guard_msgs in
#well_defined_status s1

/-! ## Context pruning -/

theorem p1 (a b c : Nat) (hc : c = 1) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

/--
info: well-definedness obligations of 'p1':
  ✓ ∀ (b : Nat), b ≠ 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations p1

/--
info: well-definedness obligations of 'p1':
  ✓ ∀ (a b c : Nat), c = 1 → b ≠ 0 → b ≠ 0
-/
#guard_msgs in
set_option well_defined.pruneContext false in
#well_defined_obligations p1

-- Hypotheses are kept when connected to the obligation through shared variables.
theorem p2 (a b c : Nat) (h : b = c) (hc : c ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

/--
info: well-definedness obligations of 'p2':
  ✓ ∀ (b c : Nat), b = c → c ≠ 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations p2

/-! ## The conditions themselves must be well defined -/

@[well_defined if [0 < 10 / d]]
def q (d : Nat) : Nat := d

theorem c1 (d : Nat) : q d = d := rfl

/--
info: well-definedness obligations of 'c1':
  ✗ ∀ (d : Nat), d ≠ 0
  ✗ ∀ (d : Nat), 0 < 10 / d
-/
#guard_msgs in
#well_defined_obligations c1

-- Each condition may assume the previous ones.
@[well_defined if [d ≠ 0, 0 < 10 / d]]
def q' (d : Nat) : Nat := d

prove_well_defined q'

@[well_defined if [0 < 10 / d, d ≠ 0]]
def q'' (d : Nat) : Nat := d

/--
error: could not prove that 'q''' is well defined, unsolved obligations:
d : Nat
⊢ d ≠ 0
-/
#guard_msgs in
prove_well_defined q''

/-! ## `@[well_defined for body]`: well defined exactly where the body is -/

-- The obligations of the body become the predicate `hdiv.WellDefinedAt`.
@[well_defined for body]
def hdiv (a b : Nat) : Nat := a / b + 1

/--
info: hdiv a b is well defined if
  hdiv.WellDefinedAt a b
where hdiv.WellDefinedAt a b unfolds to
  b ≠ 0
-/
#guard_msgs in
#well_defined hdiv

-- All obligations of the body are kept, also trivial ones, so that the conditions are exactly
-- what the code shows ...
@[well_defined for body]
def hsafe (a b : Nat) : Nat := a / (b + 1)

/--
info: hsafe a b is well defined if
  hsafe.WellDefinedAt a b
where hsafe.WellDefinedAt a b unfolds to
  b + 1 ≠ 0
-/
#guard_msgs in
#well_defined hsafe

-- ... and `well_defined_iff` removes them visibly (proven by `grind`).
well_defined_iff (a b : Nat) : hsafe a b if []

/--
info: hsafe a b is always well defined
simplified by 'hsafe.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined hsafe

@[well_defined for body]
def hif (a b : Nat) : Nat := if b = 0 then 0 else a / b

/--
info: hif a b is well defined if
  hif.WellDefinedAt a b
where hif.WellDefinedAt a b unfolds to
  ¬b = 0 → b ≠ 0
-/
#guard_msgs in
#well_defined hif

well_defined_iff (a b : Nat) : hif a b if []

-- Callers refer to the predicate instead of copying the conditions.
@[well_defined for body]
def hcomp (a b : Nat) : Nat := hdiv a b * 2 + a / 3 + hdiv a (b + 1)

/--
info: hcomp a b is well defined if
  hcomp.WellDefinedAt a b
where hcomp.WellDefinedAt a b unfolds to
  hdiv.WellDefinedAt a b ∧ 3 ≠ 0 ∧ hdiv.WellDefinedAt a (b + 1)
-/
#guard_msgs in
#well_defined hcomp

-- With `well_defined.forBodyAutoDischarge`, obligations closed by `wd_discharger` are dropped
-- when the conditions are inferred (other predicates are unfolded one layer deep).
set_option well_defined.forBodyAutoDischarge true in
@[well_defined for body]
def hcompAuto (a b : Nat) : Nat := hdiv a b * 2 + a / 3 + hdiv a (b + 1)

/--
info: hcompAuto a b is well defined if
  hcompAuto.WellDefinedAt a b
where hcompAuto.WellDefinedAt a b unfolds to
  hdiv.WellDefinedAt a b
-/
#guard_msgs in
#well_defined hcompAuto

-- The discharger unfolds the predicates (`wd_unfold`).
theorem hcomp_nonneg (a b : Nat) (h : b ≠ 0) : hcomp a b ≥ 0 := Nat.zero_le _

prove_well_defined hcomp_nonneg

theorem hcomp_nonneg' (a b : Nat) : hcomp a b ≥ 0 := Nat.zero_le _

/--
error: could not prove that 'hcomp_nonneg'' is well defined, unsolved obligations:
a b : Nat
⊢ hcomp.WellDefinedAt a b
-/
#guard_msgs in
prove_well_defined hcomp_nonneg'

-- The definitions themselves are then trivially well defined.
prove_well_defined hdiv
prove_well_defined hcomp

/--
error: `well_defined for body` cannot be used for the recursive definition 'hrec'; state its conditions explicitly
-/
#guard_msgs in
@[well_defined for body]
def hrec : Nat → Nat
  | 0 => 0
  | k + 1 => 10 / k + hrec k

-- `if body` is an explicit condition, the variable `body`.
@[well_defined if body]
def hb (body : Prop) (n : Nat) : Nat := n

/--
info: hb body n is well defined if
  body
-/
#guard_msgs in
#well_defined hb

/-! ## No blowup for stacked `for body` definitions -/

-- Each layer calls the previous one twice with different arguments; inlining the conditions
-- would give `2 ^ 12` of them. (`12 ≤ x` comes from the pattern for `-` on `Nat` above.)
@[well_defined for body] def g0 (x : Nat) : Nat := 10 / x
@[well_defined for body] def g1 (x : Nat) : Nat := g0 x + g0 (x - 1)
@[well_defined for body] def g2 (x : Nat) : Nat := g1 x + g1 (x - 2)
@[well_defined for body] def g3 (x : Nat) : Nat := g2 x + g2 (x - 3)
@[well_defined for body] def g4 (x : Nat) : Nat := g3 x + g3 (x - 4)
@[well_defined for body] def g5 (x : Nat) : Nat := g4 x + g4 (x - 5)
@[well_defined for body] def g6 (x : Nat) : Nat := g5 x + g5 (x - 6)
@[well_defined for body] def g7 (x : Nat) : Nat := g6 x + g6 (x - 7)
@[well_defined for body] def g8 (x : Nat) : Nat := g7 x + g7 (x - 8)
@[well_defined for body] def g9 (x : Nat) : Nat := g8 x + g8 (x - 9)
@[well_defined for body] def g10 (x : Nat) : Nat := g9 x + g9 (x - 10)
@[well_defined for body] def g11 (x : Nat) : Nat := g10 x + g10 (x - 11)
@[well_defined for body] def g12 (x : Nat) : Nat := g11 x + g11 (x - 12)

/--
info: g12 x is well defined if
  g12.WellDefinedAt x
where g12.WellDefinedAt x unfolds to
  g11.WellDefinedAt x ∧ 12 ≤ x ∧ g11.WellDefinedAt (x - 12)
-/
#guard_msgs in
#well_defined g12

/-! ## `well_defined_iff`: proven simplifications of the generated predicates -/

@[well_defined for body]
def kdiv (a b : Nat) : Nat := a / b + a / (2 * b)

/--
info: kdiv a b is well defined if
  kdiv.WellDefinedAt a b
where kdiv.WellDefinedAt a b unfolds to
  b ≠ 0 ∧ 2 * b ≠ 0
-/
#guard_msgs in
#well_defined kdiv

-- Without a proof, `intros; unfold kdiv.WellDefinedAt; grind` is tried.
well_defined_iff (a b : Nat) : kdiv a b if 0 < b

/-- info: kdiv.wellDefinedAt_iff (a b : Nat) : kdiv.WellDefinedAt a b ↔ 0 < b -/
#guard_msgs in
#check kdiv.wellDefinedAt_iff

-- From now on the simple condition is used.
/--
info: kdiv a b is well defined if
  0 < b
simplified by 'kdiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined kdiv

theorem kdiv_le (a b : Nat) (h : 0 < b) : kdiv a b ≤ 2 * a := by
  unfold kdiv; have := Nat.div_le_self a b; have := Nat.div_le_self a (2 * b); omega

/--
info: well-definedness obligations of 'kdiv_le':
  ✓ ∀ (b : Nat), 0 < b → 0 < b
-/
#guard_msgs in
#well_defined_obligations kdiv_le

-- With an explicit proof.
@[well_defined for body]
def ldiv (a b : Nat) : Nat := a / (b + b)

well_defined_iff (a b : Nat) : ldiv a b if b ≠ 0 := by
  intro a b; unfold ldiv.WellDefinedAt; omega

/--
info: ldiv a b is well defined if
  b ≠ 0
simplified by 'ldiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined ldiv

/--
error: the conditions of
  kdiv a b
are already simplified by 'kdiv.wellDefinedAt_iff'
-/
#guard_msgs in
well_defined_iff (a b : Nat) : kdiv a b if b ≠ 0

@[well_defined for body]
def mdiv (a b : Nat) : Nat := a / b

/--
error: could not prove the equivalence automatically
  ∀ (a b : Nat), mdiv.WellDefinedAt a b ↔ 1 < b
provide a proof with `well_defined_iff … if … := proof`
-/
#guard_msgs in
well_defined_iff (a b : Nat) : mdiv a b if 1 < b

-- `well_defined_iff` also applies to explicit conditions (`q` has `0 < 10 / d`), and the
-- equivalence has to hold.
/--
error: could not prove the equivalence automatically
  ∀ (d : Nat), 0 < 10 / d ↔ d ≠ 0
provide a proof with `well_defined_iff … if … := proof`
-/
#guard_msgs in
well_defined_iff (d : Nat) : q d if d ≠ 0

well_defined_iff (d : Nat) : q d if [d ≠ 0, d ≤ 10] := by
  intro d; rw [Nat.div_pos_iff]; omega

/--
info: q d is well defined if
  d ≠ 0
  d ≤ 10
simplified by 'q.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined q

-- A more specific pattern: `mdiv a 2` is always well defined, `mdiv a b` in general is not.
well_defined_iff (a : Nat) : mdiv a 2 if []

/--
info: mdiv 7 2 is well defined if
  True
by the pattern
  fun a b ↦ mdiv a b
simplified by 'mdiv.wellDefinedAt_iff'
-/
#guard_msgs in
#well_defined_at mdiv 7 2

/--
info: mdiv 7 3 is well defined if
  mdiv.WellDefinedAt 7 3
by the pattern
  fun a b ↦ mdiv a b
-/
#guard_msgs in
#well_defined_at mdiv 7 3

/-! ## `declare_well_defined … for body`, e.g. for imported definitions -/

-- `Nat.lcm m n := m * n / gcd m n` (from core).
declare_well_defined (m n : Nat) : Nat.lcm m n for body

/--
info: m.lcm n is well defined if
  Nat.lcm.WellDefinedAt m n
where Nat.lcm.WellDefinedAt m n unfolds to
  m.gcd n ≠ 0
-/
#guard_msgs in
#well_defined Nat.lcm

well_defined_iff (m n : Nat) : Nat.lcm m n if m ≠ 0 ∨ n ≠ 0 := by
  intro m n; unfold Nat.lcm.WellDefinedAt; simp [Nat.gcd_eq_zero_iff]; omega

/--
info: Nat.lcm 4 6 is well defined if
  4 ≠ 0 ∨ 6 ≠ 0
by the pattern
  fun m n ↦ m.lcm n
simplified by 'Nat.lcm.wellDefinedAt_iff.WellDefinedOldTest.Statement.Features'
-/
#guard_msgs in
#well_defined_at Nat.lcm 4 6

-- Declaring it again reuses the generated predicate.
#guard_msgs in
declare_well_defined (m n : Nat) : Nat.lcm m n for body

def clash (a b : Nat) : Nat := a / b

def clash.WellDefinedAt (_a _b : Nat) : Prop := True

/--
error: cannot generate 'clash.WellDefinedAt': a declaration with this name already exists (`for body` can be declared only once per definition, possibly in an imported module)
-/
#guard_msgs in
declare_well_defined (a b : Nat) : clash a b for body

/--
error: `well_defined for body` cannot be used for the recursive definition 'Nat.gcd'; state its conditions explicitly
-/
#guard_msgs in
declare_well_defined (m n : Nat) : Nat.gcd m n for body

/-- error: the pattern must be 'Nat.lcm' applied to all of its arguments, as variables -/
#guard_msgs in
declare_well_defined (m : Nat) : Nat.lcm m 2 for body

/-! ## Section variables -/

def vf (n : Nat) : Nat := n

section

variable (m n : Nat)

-- Only the variables occurring in the pattern are included (not `m`).
declare_well_defined : vf n if n ≠ 0

end

/--
info: vf 3 is well defined if
  3 ≠ 0
by the pattern
  fun n ↦ vf n
-/
#guard_msgs in
#well_defined_at vf 3

def vg (a b : Nat) : Nat := a + b

section

variable {α : Type} [Inhabited α] (n : Nat)

-- Binders and section variables can be mixed; `α` and `[Inhabited α]` are not included.
declare_well_defined (k : Nat) : vg k n if k < 5

end

/--
info: vg 2 7 is well defined if
  2 < 5
by the pattern
  fun n k ↦ vg k n
-/
#guard_msgs in
#well_defined_at vg 2 7

def vh (a b : Nat) : Nat := a / b

def vk (a : Nat) : Nat := 10 / a

section

variable {α : Type} [Inhabited α] (m n : Nat)

-- Also for `for body`: unused section variables (`α`, `m`) are not included.
declare_well_defined (k : Nat) : vh k n for body

declare_well_defined (k : Nat) : vk k for body

end

/--
info: vh 2 7 is well defined if
  vh.WellDefinedAt 2 7
by the pattern
  fun k n ↦ vh k n
-/
#guard_msgs in
#well_defined_at vh 2 7

/--
info: vk 3 is well defined if
  vk.WellDefinedAt 3
by the pattern
  fun k ↦ vk k
-/
#guard_msgs in
#well_defined_at vk 3

/-! ## `opaque`, `axiom` and constructors can be tagged -/

@[well_defined if [n ≠ 0]]
opaque op (n : Nat) : Nat

axiom ax (n : Nat) : Nat

attribute [well_defined if [n ≠ 0]] ax

structure PosNat where
  val : Nat

attribute [well_defined if [val ≠ 0]] PosNat.mk

theorem o1 : op 0 = op 0 ∧ ax 1 = ax 1 ∧ (PosNat.mk 0).val = 0 := ⟨rfl, rfl, rfl⟩

/--
info: well-definedness obligations of 'o1':
  ✗ 0 ≠ 0
  ✓ op 0 = op 0 → 1 ≠ 0
  ✗ op 0 = op 0 → ax 1 = ax 1 → 0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations o1

/-! ## Patterns: the most specific one wins -/

declare_well_defined {α : Type} [HPow α Nat α] [OfNat α 0] (a : α) (n : Nat) : a ^ n if [a ≠ 0]
declare_well_defined (a n : Nat) : a ^ n if [0 < a]

variable (a b k : Nat) (m n : Int)

/--
info: a ^ k is well defined if
  0 < a
by the pattern
  fun a n ↦ a ^ n
-/
#guard_msgs in
#well_defined_at a ^ k

/--
info: m ^ k is well defined if
  m ≠ 0
by the pattern
  fun {α} [HPow α Nat α] [OfNat α 0] a n ↦ a ^ n
-/
#guard_msgs in
#well_defined_at m ^ k

/-! ## Equally specific patterns are combined -/

/--
warning: the pattern
  fun a b ↦ a / b
already has other well-definedness conditions; all of them apply
-/
#guard_msgs in
declare_well_defined (a b : Nat) : a / b if [a < 100]

/--
info: a / b is well defined if
  b ≠ 0
  a < 100
by the patterns
  fun a b ↦ a / b
  fun a b ↦ a / b
-/
#guard_msgs in
#well_defined_at a / b

/-! ## Patterns also match terms with extra arguments -/

def table (n : Nat) : Nat → Nat := fun k => k / n

declare_well_defined (n : Nat) : table n if [n ≠ 0]

/--
info: table 0 5 is well defined if
  0 ≠ 0
by the pattern
  fun n ↦ table n
-/
#guard_msgs in
#well_defined_at table 0 5

/-! ## `local` and `scoped` patterns -/

section

local declare_well_defined (a b : Nat) : a * b if [a ≠ b]

/--
info: a * b is well defined if
  a ≠ b
by the pattern
  fun a b ↦ a * b
-/
#guard_msgs in
#well_defined_at a * b

end

/--
info: no well-definedness conditions are known for
  a * b
-/
#guard_msgs in
#well_defined_at a * b

namespace Foo

scoped declare_well_defined (a b : Nat) : a + b if [a ≠ b]

end Foo

/--
info: no well-definedness conditions are known for
  a + b
-/
#guard_msgs in
#well_defined_at a + b

open Foo in
/--
info: a + b is well defined if
  a ≠ b
by the pattern
  fun a b ↦ a + b
-/
#guard_msgs in
#well_defined_at a + b
