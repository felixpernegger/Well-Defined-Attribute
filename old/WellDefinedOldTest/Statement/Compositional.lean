import WellDefinedOld

/-! Tests for `prove_well_defined` on functions as arguments, untagged definitions, and
`match`. -/

set_option linter.unusedVariables false

open WellDefined

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

@[well_defined if [b ≠ 0]]
def safeDiv (a b : Nat) : Nat := a / b

/-! ## Functions passed as arguments must be well defined everywhere ... -/

-- `safeDiv 10` is eta-expanded to `fun b => safeDiv 10 b`.
theorem h1 (l : List Nat) : (l.map (safeDiv 10)).length = l.length := List.length_map ..

/--
error: could not prove that 'h1' is well defined, unsolved obligations:
b : Nat
⊢ b ≠ 0
-/
#guard_msgs in
prove_well_defined h1

theorem h2 (l : List Nat) : (l.map (10 / ·)).length = l.length := List.length_map ..

/--
error: could not prove that 'h2' is well defined, unsolved obligations:
x✝ : Nat
⊢ x✝ ≠ 0
-/
#guard_msgs in
prove_well_defined h2

-- Variables and total functions need nothing.
theorem h3 (f : Nat → Nat) : (List.map f [1, 2]).length = 2 := rfl

prove_well_defined h3

-- A fully applied composition is checked pointwise.
theorem h4 (b : Nat) (hb : b ≠ 0) : ((· / b) ∘ (· + 1)) 3 = 4 / b := rfl

prove_well_defined h4

/-! ## ... unless the consumer says how much of the domain it needs, using `DefinedAt` -/

declare_well_defined {α β : Type} (f : α → β) (l : List α) : l.map f if [∀ x ∈ l, DefinedAt f x]

theorem h5 : ([1, 2].map (safeDiv 10)).length = 2 := rfl

prove_well_defined h5

/--
info: well-definedness obligations of 'h5':
  ✓ ∀ (x : Nat), x ∈ [1, 2] → x ≠ 0
-/
#guard_msgs in
#well_defined_obligations h5

theorem h6 : ([0, 2].map (safeDiv 10)).length = 2 := rfl

/--
error: could not prove that 'h6' is well defined, unsolved obligations:
⊢ ∀ (x : Nat), x ∈ [0, 2] → x ≠ 0
-/
#guard_msgs in
prove_well_defined h6

/-! ## Untagged definitions are treated like `@[well_defined if []]` -/

-- `helper` has junk values, but it is untagged, so it counts as always well defined: at a use
-- only its arguments are checked.
def helper (x : Nat) : Nat := 10 / x

theorem u1 (x : Nat) : helper x ≤ 10 := Nat.div_le_self _ _

/-- info: 'u1' has no well-definedness obligations -/
#guard_msgs in
#well_defined_obligations u1

theorem u2 (b : Nat) : helper (10 / b) ≤ 10 := Nat.div_le_self _ _

/--
error: could not prove that 'u2' is well defined, unsolved obligations:
b : Nat
⊢ b ≠ 0
-/
#guard_msgs in
prove_well_defined u2

-- Arguments are checked even if the body of the definition does not use them.
def constFun (_ : Nat) : Nat := 5

theorem u3 : constFun (1 / 0) = 5 := rfl

/--
error: could not prove that 'u3' is well defined, unsolved obligations:
⊢ 0 ≠ 0
-/
#guard_msgs in
prove_well_defined u3

-- Whether the body of the untagged definition is well defined is a separate question, listed by
-- `#well_defined_obligations` ...
/--
info: well-definedness obligations of 'helper':
  ✗ ∀ (x : Nat), x ≠ 0
-/
#guard_msgs in
#well_defined_obligations helper

-- ... and `@[well_defined for body]` makes the junk values of the body visible to callers.
@[well_defined for body]
def helper' (x : Nat) : Nat := 10 / x

theorem u4 (x : Nat) : helper' x ≤ 10 := Nat.div_le_self _ _

/--
error: could not prove that 'u4' is well defined, unsolved obligations:
x : Nat
⊢ helper'.WellDefinedAt x
-/
#guard_msgs in
prove_well_defined u4

/-! ## `match`: each alternative knows its pattern -/

def m1 (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => 10 / n

/--
info: well-definedness obligations of 'm1':
  ✓ ∀ (n k : Nat), n = k.succ → n ≠ 0
-/
#guard_msgs in
#well_defined_obligations m1

def m2 (n : Nat) : Nat :=
  match n with
  | 0 => 10 / n
  | k + 1 => 0

/--
info: well-definedness obligations of 'm2':
  ✗ ∀ (n : Nat), n = 0 → n ≠ 0
-/
#guard_msgs in
#well_defined_obligations m2

def m3 (x : Option Nat) : Nat :=
  match x with
  | none => 0
  | some k => if k = 0 then 0 else 10 / k

/--
info: well-definedness obligations of 'm3':
  ✓ ∀ (x : Option Nat) (k : Nat), x = some k → ¬k = 0 → k ≠ 0
-/
#guard_msgs in
#well_defined_obligations m3
