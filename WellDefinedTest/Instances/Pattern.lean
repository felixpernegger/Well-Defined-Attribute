module

public import WellDefined
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Approach C: conditions on term patterns with `declare_well_defined`. -/

@[expose] public section

-- Only tags: their certificates (of declarations of other modules) are private.
set_option linter.privateModule false

declare_well_defined (a b : ℕ) : a / b if [b ≠ 0]
declare_well_defined (a b : ℕ) : a - b if [b ≤ a]
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Type*} [DivisionRing α] (a b : α) : a / b if [b ≠ 0]
set_option linter.wellDefined.trusted false in
declare_well_defined trusted {α : Type*} [DivisionRing α] (a : α) : a⁻¹ if [a ≠ 0]
declare_well_defined (x : ℝ) : Real.log x if [0 < x]

variable (a b : ℕ) (x y : ℝ) (q r : ℚ) (z w : ℂ) (m n : ℤ)

/-! ## Natural numbers -/

/--
info: a / b is well defined if
  b ≠ 0
by the pattern
  fun a b ↦ a / b
-/
#guard_msgs in
#well_defined_at a / b

/--
info: a - b is well defined if
  b ≤ a
by the pattern
  fun a b ↦ a - b
-/
#guard_msgs in
#well_defined_at a - b

/--
info: 7 - (a + 1) is well defined if
  a + 1 ≤ 7
by the pattern
  fun a b ↦ a - b
-/
#guard_msgs in
#well_defined_at 7 - (a + 1)

/-! ## One declaration covers every `DivisionRing` -/

/--
info: x / y is well defined if
  y ≠ 0
by the pattern
  fun {α} [DivisionRing α] a b ↦ a / b
-/
#guard_msgs in
#well_defined_at x / y

/--
info: q / r is well defined if
  r ≠ 0
by the pattern
  fun {α} [DivisionRing α] a b ↦ a / b
-/
#guard_msgs in
#well_defined_at q / r

/--
info: z / w is well defined if
  w ≠ 0
by the pattern
  fun {α} [DivisionRing α] a b ↦ a / b
-/
#guard_msgs in
#well_defined_at z / w

/--
info: x⁻¹ is well defined if
  x ≠ 0
by the pattern
  fun {α} [DivisionRing α] a ↦ a⁻¹
-/
#guard_msgs in
#well_defined_at x⁻¹

section Generic

variable {K : Type} [Field K] (c d : K)

/--
info: c / d is well defined if
  d ≠ 0
by the pattern
  fun {α} [DivisionRing α] a b ↦ a / b
-/
#guard_msgs in
#well_defined_at c / d

end Generic

/-! ## Function applications -/

/--
info: Real.log (x + 1) is well defined if
  0 < x + 1
by the pattern
  fun x ↦ Real.log x
-/
#guard_msgs in
#well_defined_at Real.log (x + 1)

/-! ## Non-matches: `ℤ` is not a division ring, and subtraction on `ℝ` is total -/

/--
info: no well-definedness conditions are known for
  m / n
-/
#guard_msgs in
#well_defined_at m / n

/--
info: no well-definedness conditions are known for
  x - y
-/
#guard_msgs in
#well_defined_at x - y

/-! ## Errors -/

/--
error: the variable 'b' does not occur in the pattern
  a + 1
-/
#guard_msgs in
declare_well_defined (a b : ℕ) : a + 1 if [b ≠ 0]

/-- error: the head of the pattern must be a constant -/
#guard_msgs in
declare_well_defined (a : ℕ) : a if [a ≠ 0]

/--
error: Type mismatch
  a
has type
  ℕ
but is expected to have type
  Prop
-/
#guard_msgs in
declare_well_defined (a : ℕ) : a + 1 if [a]
