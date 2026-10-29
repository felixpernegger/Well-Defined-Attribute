module

public import WellDefined

/-! Tests for the checks of `@[well_defined]` on functions as arguments (also with `DefinedAt`),
untagged definitions, and `match`. -/

@[expose] public section

set_option linter.unusedVariables false
-- Untagged definitions are tested on purpose (the linter has its own tests in `Linter.lean`).
set_option linter.wellDefined.untagged false

open WellDefined

declare_well_defined (a b : Nat) : a / b if [b ≠ 0]

@[well_defined if [b ≠ 0]]
def safeDiv (a b : Nat) : Nat := a / b

/-! ## Functions passed as arguments must be well defined everywhere ... -/

-- `safeDiv 10` is eta-expanded to `fun b => safeDiv 10 b`.
theorem h1 (l : List Nat) : (l.map (safeDiv 10)).length = l.length := List.length_map ..

/--
error: could not prove that 'h1' is well defined assuming its conditions, unsolved obligations:
l : List Nat
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations h1` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] h1

theorem h2 (l : List Nat) : (l.map (10 / ·)).length = l.length := List.length_map ..

/--
error: could not prove that 'h2' is well defined assuming its conditions, unsolved obligations:
l : List Nat
x✝ : Nat
⊢ x✝ ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations h2` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] h2

-- Variables and total functions need nothing.
theorem h3 (f : Nat → Nat) : (List.map f [1, 2]).length = 2 := rfl

attribute [well_defined] h3

-- A fully applied composition is checked pointwise.
theorem h4 (b : Nat) (hb : b ≠ 0) : ((· / b) ∘ (· + 1)) 3 = 4 / b := rfl

attribute [well_defined] h4

/-! ## ... unless the consumer says how much of the domain it needs, using `DefinedAt` -/

declare_well_defined {α β : Type} (f : α → β) (l : List α) : l.map f if [∀ x ∈ l, DefinedAt (f x)]

theorem h5 : ([1, 2].map (safeDiv 10)).length = 2 := rfl

attribute [well_defined] h5

/--
info: h5 is well defined if
  ∀ (x : Nat), x ∈ [1, 2] → x ≠ 0
-/
#guard_msgs in
#well_defined_obligations h5

theorem h6 : ([0, 2].map (safeDiv 10)).length = 2 := rfl

/--
error: could not prove that 'h6' is well defined assuming its conditions, unsolved obligations:
⊢ ∀ (x : Nat), x ∈ [0, 2] → x ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations h6` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] h6

/-! ## Untagged definitions are treated like `@[well_defined if []]` -/

-- `helper` has junk values, but it is untagged, so it counts as always well defined: at a use
-- only its arguments are checked.
def helper (x : Nat) : Nat := 10 / x

theorem u1 (x : Nat) : helper x ≤ 10 := Nat.div_le_self _ _

/--
info: u1 x is always well defined
-/
#guard_msgs in
#well_defined_obligations u1

theorem u2 (b : Nat) : helper (10 / b) ≤ 10 := Nat.div_le_self _ _

/--
error: could not prove that 'u2' is well defined assuming its conditions, unsolved obligations:
b : Nat
⊢ b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations u2` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] u2

-- Arguments are checked even if the body of the definition does not use them.
def constFun (_ : Nat) : Nat := 5

theorem u3 : constFun (1 / 0) = 5 := rfl

/--
error: could not prove that 'u3' is well defined assuming its conditions, unsolved obligations:
⊢ 0 ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations u3` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] u3

-- Whether the body of the untagged definition is well defined is a separate question:
-- `#well_defined_obligations` only warns that parts of it are tagged ...
/--
info: helper x is always well defined, as it is untagged.

Warning: Parts of the definition of helper x are tagged.
-/
#guard_msgs in
#well_defined_obligations helper

-- ... and tagging it makes its junk values visible to callers: the tag checks the body.
/--
error: could not prove that 'helper'' is well defined assuming its conditions, unsolved obligations:
x : Nat
⊢ x ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations helper'` shows what is missing)
-/
#guard_msgs in
@[well_defined]
def helper' (x : Nat) : Nat := 10 / x

@[well_defined if x ≠ 0]
def helper'' (x : Nat) : Nat := 10 / x

theorem u4 (x : Nat) : helper'' x ≤ 10 := Nat.div_le_self _ _

/--
error: could not prove that 'u4' is well defined assuming its conditions, unsolved obligations:
x : Nat
⊢ x ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations u4` shows what is missing)
-/
#guard_msgs in
attribute [well_defined] u4

/-! ## `DefinedAt` on the function parameters of a definition

The conditions of a definition may constrain a function parameter `f` with `DefinedAt (f x)`. Its
value may then only apply `f` where this holds; uses replace `DefinedAt (f x)` by the conditions of
the function passed. -/

@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def sumBelow (f : Nat → Nat) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => f k + sumBelow f k

-- Applying `f` (and the recursive call, by the condition of `sumBelow`) gives `DefinedAt`
-- obligations, closed by the condition.
/--
info: sumBelow f n is well defined if
  ∀ (m : Nat), m < n → DefinedAt (f m)
but its definition also needs
  ∀ (k : Nat), n = k.succ → DefinedAt (f k)
  ∀ (k : Nat), n = k.succ → ∀ (m : Nat), m < k → DefinedAt (f m)
-/
#guard_msgs in
#well_defined_obligations sumBelow

-- The condition is not enough to apply `f` elsewhere.
/--
error: could not prove that 'sumUpTo' is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
n : Nat
h_wd : ∀ (m : Nat), m < n → DefinedAt (f m)
⊢ DefinedAt (f n)
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations sumUpTo` shows what is missing)
-/
#guard_msgs in
@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def sumUpTo (f : Nat → Nat) (n : Nat) : Nat := f n + sumBelow f n

-- Passing `f` to a consumer without `DefinedAt` conditions needs it everywhere.
/--
error: could not prove that 'mapAll' is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat
n : Nat
h_wd : ∀ (m : Nat), m < n → DefinedAt (f m)
a✝ : Nat
⊢ DefinedAt (f a✝)
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations mapAll` shows what is missing)
-/
#guard_msgs in
@[well_defined if ∀ m, m < n → DefinedAt (f m)]
def mapAll (f : Nat → Nat) (n : Nat) : List Nat := Option.map f (some n) |>.toList

-- A parameter not constrained by `DefinedAt` is assumed to be total.
@[well_defined]
def sumTotal (f : Nat → Nat) (n : Nat) : Nat := sumBelow f n + f n

-- At uses, `DefinedAt (f m)` becomes the conditions of the function passed.
@[well_defined]
def useSum : Nat := sumBelow (fun m => safeDiv 10 (m + 1)) 5

/--
error: could not prove that 'useSumBad' is well defined assuming its conditions, unsolved obligations:
⊢ ∀ (m : Nat), m < 5 → m ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations useSumBad` shows what is missing)
-/
#guard_msgs in
@[well_defined]
def useSumBad : Nat := sumBelow (safeDiv 10) 5

/-! ## `DefinedAt` on functions of several arguments

`DefinedAt t` asks for the conditions of the expression `t`, so `DefinedAt (f a b)` covers a binary
function argument `f`, whether it is a constant, a partial application or a `fun`. -/

declare_well_defined (a b : Nat) : Nat.sub a b if [b ≤ a]

def apply2 (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

declare_well_defined (f : Nat → Nat → Nat) (a b : Nat) : apply2 f a b if DefinedAt (f a b)

theorem app2Sub : apply2 Nat.sub 5 3 = 2 := rfl

/--
info: app2Sub is well defined if
  3 ≤ 5
-/
#guard_msgs in
#well_defined_obligations app2Sub

theorem app2SubBad : apply2 (· - ·) 3 5 = 0 := rfl

/--
info: app2SubBad is well defined if
  5 ≤ 3
-/
#guard_msgs in
#well_defined_obligations app2SubBad

theorem app2DivBad : apply2 safeDiv 1 0 = 0 := rfl

/--
info: app2DivBad is well defined if
  0 ≠ 0
-/
#guard_msgs in
#well_defined_obligations app2DivBad

-- A binary function parameter: applying it is the obligation `DefinedAt (f a b)`.
@[well_defined if ∀ a b, b ≤ a → DefinedAt (f a b)]
def diffs (f : Nat → Nat → Nat) (n : Nat) : Nat := f (n + 1) n

/--
info: diffs f n is well defined if
  ∀ (a b : Nat), b ≤ a → DefinedAt (f a b)
but its definition also needs
  DefinedAt (f (n + 1) n)
-/
#guard_msgs in
#well_defined_obligations diffs

/--
error: could not prove that 'diffsBad' is well defined assuming its conditions, unsolved obligations:
f : Nat → Nat → Nat
n : Nat
h_wd : ∀ (a b : Nat), b ≤ a → DefinedAt (f a b)
⊢ DefinedAt (f n (n + 1))
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations diffsBad` shows what is missing)
-/
#guard_msgs in
@[well_defined if ∀ a b, b ≤ a → DefinedAt (f a b)]
def diffsBad (f : Nat → Nat → Nat) (n : Nat) : Nat := f n (n + 1)

-- At uses, the condition becomes the conditions of the function passed, at both arguments.
@[well_defined]
def useDiffs : Nat := diffs Nat.sub 4 + diffs (fun a b => a - b) 4

/--
error: could not prove that 'useDiffsBad' is well defined assuming its conditions, unsolved obligations:
⊢ ∀ (a b : Nat), b ≤ a → b ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations useDiffsBad` shows what is missing)
-/
#guard_msgs in
@[well_defined]
def useDiffsBad : Nat := diffs safeDiv 4

/-! ## `match`: each alternative knows its pattern -/

@[well_defined]
def m1 (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => 10 / n

/--
info: m1 n is declared always well defined, but its definition needs
  ∀ (k : Nat), n = k.succ → n ≠ 0
-/
#guard_msgs in
#well_defined_obligations m1

/--
error: could not prove that 'm2' is well defined assuming its conditions, unsolved obligations:
n : Nat
h : n = 0
⊢ n ≠ 0
(prove them with `@[well_defined … by tac]`; `#well_defined_obligations m2` shows what is missing)
-/
#guard_msgs in
@[well_defined]
def m2 (n : Nat) : Nat :=
  match n with
  | 0 => 10 / n
  | k + 1 => 0

/--
info: m2 n is declared always well defined, but its definition needs
  n = 0 → n ≠ 0
-/
#guard_msgs in
#well_defined_obligations m2

@[well_defined]
def m3 (x : Option Nat) : Nat :=
  match x with
  | none => 0
  | some k => if k = 0 then 0 else 10 / k

/--
info: m3 x is always well defined
-/
#guard_msgs in
#well_defined_obligations m3
