module

public import WellDefined

/-! Conditions on the function implementing an instance also cover the notation: it is unfolded
through the instances (`a / b` ~> `Div.div a b` ~> `Nat.div a b`) until a pattern matches. -/

@[expose] public section

declare_well_defined (x y : Nat) : Nat.div x y if [y ≠ 0]
declare_well_defined (x y : Nat) : Nat.sub x y if [y ≤ x]
declare_well_defined (x y : Nat) : Nat.mod x y if [y ≠ 0]

variable (a b : Nat)

/--
info: a / b is well defined if
  b ≠ 0
by the pattern
  fun x y ↦ x.div y
after unfolding to
  a.div b
-/
#guard_msgs in
#well_defined_at a / b

/--
info: a - b is well defined if
  b ≤ a
by the pattern
  fun x y ↦ x.sub y
after unfolding to
  a.sub b
-/
#guard_msgs in
#well_defined_at a - b

/--
info: a % b is well defined if
  b ≠ 0
by the pattern
  fun x y ↦ x.mod y
after unfolding to
  a.mod b
-/
#guard_msgs in
#well_defined_at a % b

/--
info: a.div b is well defined if
  b ≠ 0
by the pattern
  fun x y ↦ x.div y
-/
#guard_msgs in
#well_defined_at Nat.div a b

/--
info: no well-definedness conditions are known for
  a.pred
-/
#guard_msgs in
#well_defined_at a.pred

example (h : well_defined% Nat.div a b) : 0 < b := Nat.pos_of_ne_zero h
example : well_defined% Nat.sub 5 3 := by decide
