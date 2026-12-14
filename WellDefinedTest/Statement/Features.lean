module

public import WellDefined

/-! Tests for the `@[well_defined]` attribute, certificates, `#well_defined_obligations`, the
context of obligations, mutual definitions, well-definedness of conditions, more kinds of tagged
declarations, and pattern matching (specificity, extra arguments, `local`/`scoped`). -/

@[expose] public section

set_option linter.unusedVariables false
-- Untagged definitions are tested on purpose (the linter has its own tests in `Linter.lean`).
set_option linter.wellDefined.untagged false
-- Patterns of these tests are not always proven (the check has its own tests).
set_option linter.wellDefined.trusted false

open WellDefined

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]
declare_well_defined (a b : Nat) : a - b if [b ≤ a]

/-! ## The `@[well_defined]` attribute -/

@[well_defined]
theorem a1 (a b : Nat) (h : b ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

/-- info: a1.well_defined (a b : Nat) (h : b ≠ 0) : b ≠ 0 -/
#guard_msgs in
#check a1.well_defined

/--
error: could not prove that 'a2' is well defined assuming its conditions, unsolved obligations:
a b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations a2` shows what is missing)
-/
#guard_msgs in
@[well_defined]
theorem a2 (a b : Nat) : a / b ≤ a := Nat.div_le_self _ _

@[well_defined]
def d1 (a b : Nat) : Nat := if b = 0 then 0 else a / b

/-! ## Conjectures stated as `def X : Prop := …`

`@[well_defined]` also checks the value of a definition, i.e. here the statement. -/

def conjDiv : Prop := ∀ n : Nat, 10 / n = 2

/--
error: could not prove that 'conjDiv' is well defined assuming its conditions, unsolved obligations:
n : Nat
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
attribute [well_defined] conjDiv

def conjDiv2 : Prop := ∀ n : Nat, n ≠ 0 → 10 / n = 2

attribute [well_defined] conjDiv2

theorem conjThm : ∀ n : Nat, n ≠ 0 → 10 / n ≤ 10 := fun _ _ => Nat.div_le_self _ _

attribute [well_defined] conjThm

-- `well_defined.checkValues false` only checks the parameters and the type (and the linter warns).
def conjDiv3 : Prop := ∀ n : Nat, 10 / n = 3

/--
warning: 'conjDiv3' is tagged `@[well_defined]` without checking that its conditions make its value well defined (`well_defined.checkValues` is `false`)

Note: This linter can be disabled with `set_option linter.wellDefined.uncheckedValue false`
-/
#guard_msgs in
set_option well_defined.checkValues false in
attribute [well_defined] conjDiv3

/-! ## Certificates -/

-- A declaration that has the name of the certificate prevents tagging.
theorem fake.well_defined : True := trivial
theorem fake : True := trivial

/--
error: cannot generate the certificate 'fake.well_defined': a declaration with this name already exists (is 'fake' already tagged `@[well_defined]`?)
-/
#guard_msgs in
attribute [well_defined] fake

/-! ## `#well_defined_obligations`

It shows the conditions, in terms of the parameters, and the obligations of the definition that
do not follow directly from them; for a declaration without conditions, its obligations. -/

@[well_defined if y ≤ x]
def ob1 (x y : Nat) : Nat := x - y

/--
info: ob1 x y is well defined if
  y ≤ x
-/
#guard_msgs in
#well_defined_obligations ob1

-- Arguments may be supplied: the conditions and obligations are instantiated.
/--
info: ob1 1 y is well defined if
  y ≤ 1
-/
#guard_msgs in
#well_defined_obligations ob1 1

/--
info: ob1 (5 / 0) 2 is well defined if
  2 ≤ 5 / 0
  0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations ob1 (5 / 0) 2

-- A definition shows the conditions of its tag only: its check proves that they cover its value
-- (here `1 ≤ n`, from `n ≠ 0`).
@[well_defined if n ≠ 0]
def ob2 (n : Nat) : Nat := n - 1

/--
info: ob2 n is well defined if
  n ≠ 0
-/
#guard_msgs in
#well_defined_obligations ob2

-- A definition without tag is always well defined, with a warning if it uses terms with conditions.
def ob3 (x : Nat) : Nat := 10 / x

/--
info: ob3 x is always well defined, as it is untagged.

Warning: The definition of ob3 x uses terms that have conditions:
  10 / x
-/
#guard_msgs in
#well_defined_obligations ob3

-- A hypothesis only covers the parameters after it.
theorem ob4 (a b : Nat) (h : a / b = 1) (hb : b ≠ 0) (h' : a / b = 1) : True := trivial

/--
info: ob4 a b h hb h' is well defined if
  b ≠ 0
-/
#guard_msgs in
#well_defined_obligations ob4

-- Implicit parameters that the conditions may mention are shown in braces.
theorem ob5 {b : Nat} (a : Nat) (hb : 0 < b) : a / b ≤ a := Nat.div_le_self _ _

/--
info: ob5 {b} a hb is well defined if
  0 < b → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations ob5

-- `DefinedAt` on a supplied function is replaced by its conditions.
@[well_defined if ∀ a b, b ≤ a → DefinedAt (f a b)]
def ob6 (f : Nat → Nat → Nat) (n : Nat) : Nat := f (n + 1) n

/--
info: ob6 f n is well defined if
  ∀ (a b : Nat), b ≤ a → DefinedAt (f a b)
-/
#guard_msgs in
#well_defined_obligations ob6

/--
info: ob6 (fun x1 x2 ↦ x1 - x2) n is well defined if
  ∀ (a b : Nat), b ≤ a → b ≤ a
-/
#guard_msgs in
#well_defined_obligations ob6 (· - ·)

/-! ## Obligations keep the whole context -/

-- Hypotheses unrelated to the obligation are kept too.
theorem p1 (a b c : Nat) (hc : c = 1) (h : 0 < b) : a / b ≤ a := Nat.div_le_self _ _

/--
info: p1 a b c hc h is well defined if
  c = 1 → 0 < b → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations p1

theorem p2 (a b c : Nat) (h : b = c) (hc : c ≠ 0) : a / b ≤ a := Nat.div_le_self _ _

/--
info: p2 a b c h hc is well defined if
  b = c → c ≠ 0 → b ≠ 0
-/
#guard_msgs in
#well_defined_obligations p2

/-! ## The conditions themselves must be well defined -/

/--
error: could not prove that 'q' is well defined assuming its conditions, unsolved obligations:
d : Nat
⊢ d ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if [0 < 10 / d]]
def q (d : Nat) : Nat := d

-- At uses, both the conditions and their well-definedness are obligations.
theorem c1 (d : Nat) : q d = d := rfl

/--
info: c1 d is well defined if
  d ≠ 0
  0 < 10 / d
-/
#guard_msgs in
#well_defined_obligations c1

-- Each condition may assume the previous ones.
@[well_defined if [d ≠ 0, 0 < 10 / d]]
def q' (d : Nat) : Nat := d

/--
error: could not prove that 'q''' is well defined assuming its conditions, unsolved obligations:
d : Nat
⊢ d ≠ 0
(prove them with `@[well_defined … by tac]`)
-/
#guard_msgs in
@[well_defined if [0 < 10 / d, d ≠ 0]]
def q'' (d : Nat) : Nat := d

/-! ## Mutual definitions

The conditions of a definition are registered when it is tagged, so a definition of a mutual
block cannot be checked against the conditions of a partner tagged after it. -/

mutual
def ev (n : Nat) : Bool := match n with
  | 0 => true
  | k + 1 => od k
def od (n : Nat) : Bool := match n with
  | 0 => false
  | k + 1 => ev k
end

/--
error: the value of 'ev' uses 'od' of the same mutual block, which has no well-definedness conditions yet; declare them first with `declare_well_defined trusted`, then tag 'ev' with `attribute [well_defined …] ev`
-/
#guard_msgs in
attribute [well_defined if n ≤ 100] ev

-- Declaring the partner's conditions first (trusted, `od` is checked by its tag below) works.
declare_well_defined trusted (n : Nat) : od n if n ≤ 100

attribute [well_defined if n ≤ 100] ev
attribute [well_defined if n ≤ 100] od

/-- info: od n is well defined if
  n ≤ 100
-/
#guard_msgs in
#well_defined od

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
info: o1 is well defined if
  0 ≠ 0
  op 0 = op 0 → 1 ≠ 0
  op 0 = op 0 → ax 1 = ax 1 → 0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations o1

/-! ## Patterns: the most specific one wins -/

declare_well_defined {α : Type} [HPow α Nat α] [OfNat α 0] (a : α) (n : Nat) : a ^ n if [a ≠ 0]

-- The linter `linter.wellDefined.override` reports what the more specific pattern replaces.
/--
warning: the pattern
  fun a n ↦ a ^ n
overrides well-definedness conditions that are already declared: the terms it matches no longer need
  a ≠ 0
which they needed by the pattern
  fun {α} [HPow α Nat α] [OfNat α 0] a n ↦ a ^ n

Note: This linter can be disabled with `set_option linter.wellDefined.override false`
-/
#guard_msgs in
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

declare_well_defined trusted (n : Nat) : table n if [n ≠ 0]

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

/-! ## `declare_well_defined` is checked like the attribute

The pattern's variable types, its conditions and its value (the definition at its head, or the
instance projection at its head unfolded) are checked; `by tac` proves the remaining obligations,
and a certificate is added (private for a head of another module). `trusted` skips the check. -/

def dw1 (a b : Nat) : Nat := a - b
declare_well_defined (a b : Nat) : dw1 a b if b ≤ a

/-- info: dw1.well_defined (a b : Nat) (h_wd : b ≤ a) : b ≤ a -/
#guard_msgs in
#check dw1.well_defined

def dw2 (a b : Nat) : Nat := a - b

/--
error: could not prove that the pattern
  fun a b ↦ dw2 a b
is well defined assuming its conditions, unsolved obligations:
a : Nat
h_wd : a < 10
b : Nat
⊢ b ≤ a
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
declare_well_defined (a b : Nat) : dw2 a b if a < 10

-- The conditions stay registered.
/--
info: dw2 1 2 is well defined if
  1 < 10
by the pattern
  fun a b ↦ dw2 a b
-/
#guard_msgs in
#well_defined_at dw2 1 2

def DwGood (a b : Nat) : Prop := b ≤ a
def dw3 (a b : Nat) : Nat := a - b
declare_well_defined (a b : Nat) : dw3 a b if DwGood a b by exact h_wd

-- The conditions are checked too, each assuming the previous ones.
def dw4 (d : Nat) : Nat := d
declare_well_defined (d : Nat) : dw4 d if [d ≠ 0, 0 < 10 / d]

def dw5 (d : Nat) : Nat := d

/--
error: could not prove that the pattern
  fun d ↦ dw5 d
is well defined assuming its conditions, unsolved obligations:
d : Nat
⊢ d ≠ 0
(prove them with `declare_well_defined … by tac`)
-/
#guard_msgs in
declare_well_defined (d : Nat) : dw5 d if 0 < 10 / d

-- A head of another module: the value of `Nat.pred` is checked, the certificate is private.
declare_well_defined (n : Nat) : Nat.pred n if 0 < n

/-- info: Nat.pred.well_defined : True -/
#guard_msgs in
#check Nat.pred.well_defined

def dw6 (a b : Nat) : Nat := a - b

/--
warning: the conditions of the pattern
  fun a b ↦ dw6 a b
are trusted: they are not checked to make it well defined

Note: This linter can be disabled with `set_option linter.wellDefined.trusted false`
-/
#guard_msgs in
set_option linter.wellDefined.trusted true in
declare_well_defined trusted (a b : Nat) : dw6 a b if a < 10

def dw7 (a b : Nat) : Nat := a - b

/-- error: a `trusted` pattern is not checked, the tactic is not used -/
#guard_msgs in
declare_well_defined trusted (a b : Nat) : dw7 a b if a < 10 by sorry
