import WellDefinedOldMathlib.Core

/-!
# Tags of core in the mirror

One representative term per shape of tag in the mirror of core
(`Archive/WellDefinedOldMathlib/Init/`): notation that resolves to a tagged function by unfolding
its instance, the generic `xs[i]!`, plain functions, and `panic!`, which is always junk.
-/

set_option linter.unusedVariables false

open WellDefined

section
variable (n m : Nat) (a b : Int) (l : List Nat) (xs : Array Nat) (o : Option Nat) (q r : Rat)
  (i j : Fin 5) (s : String)

-- `-` on `Nat` resolves to the tag of `Nat.sub` by unfolding the instance.
/--
info: n - m is well defined if
  m ≤ n
by the pattern
  fun a b ↦ a.sub b
after unfolding to
  n.sub m
-/
#guard_msgs in
#well_defined_at n - m

-- `/` on `Nat` needs exact division (`Init.Data.Nat.Div.Basic`).
/--
info: n / m is well defined if
  m ∣ n
  m ≠ 0
by the pattern
  fun a b ↦ a.div b
after unfolding to
  n.div m
-/
#guard_msgs in
#well_defined_at n / m

-- `%` on `Nat`: `n % 0 = n` is a stated convention, tagged as junk.
/--
info: n % m is well defined if
  0 < m
by the pattern
  fun a b ↦ a.mod b
after unfolding to
  n.mod m
-/
#guard_msgs in
#well_defined_at n % m

-- `/` on `Int` is `Int.ediv`.
/--
info: a / b is well defined if
  b ∣ a
  b ≠ 0
by the pattern
  fun a b ↦ a.ediv b
after unfolding to
  a.ediv b
-/
#guard_msgs in
#well_defined_at a / b

-- `%` on `Int` is `Int.emod`.
/--
info: a % b is well defined if
  b ≠ 0
by the pattern
  fun a b ↦ a.emod b
after unfolding to
  a.emod b
-/
#guard_msgs in
#well_defined_at a % b

-- Plain functions.
/--
info: n.pred is well defined if
  0 < n
by the pattern
  fun n ↦ n.pred
-/
#guard_msgs in
#well_defined_at n.pred

/--
info: a.toNat is well defined if
  0 ≤ a
by the pattern
  fun n ↦ n.toNat
-/
#guard_msgs in
#well_defined_at a.toNat

/--
info: n.log2 is well defined if
  n ≠ 0
by the pattern
  fun n ↦ n.log2
-/
#guard_msgs in
#well_defined_at Nat.log2 n

-- One generic tag covers `xs[i]!` for every collection, with its own validity predicate.
/--
info: l[n]! is well defined if
  n < l.length
by the pattern
  fun {coll} {idx} {elem} {valid} [GetElem? coll idx elem valid] [Inhabited elem] xs i ↦ xs[i]!
-/
#guard_msgs in
#well_defined_at l[n]!

/--
info: xs[n]! is well defined if
  n < xs.size
by the pattern
  fun {coll} {idx} {elem} {valid} [GetElem? coll idx elem valid] [Inhabited elem] xs i ↦ xs[i]!
-/
#guard_msgs in
#well_defined_at xs[n]!

-- Out-of-bounds `List.set` returns the list unchanged.
/--
info: l.set n m is well defined if
  n < l.length
by the pattern
  fun {α} l n a ↦ l.set n a
-/
#guard_msgs in
#well_defined_at l.set n m

/--
info: Char.ofNat n is well defined if
  n.isValidChar
by the pattern
  fun n ↦ Char.ofNat n
-/
#guard_msgs in
#well_defined_at Char.ofNat n

-- `Option.get!` panics on `none`.
/--
info: o.get! is well defined if
  o ≠ none
by the pattern
  fun {α} [Inhabited α] o ↦ o.get!
-/
#guard_msgs in
#well_defined_at o.get!

-- `/` on `Rat` is `Rat.div`, with `q / 0 = 0`.
/--
info: q / r is well defined if
  r ≠ 0
by the pattern
  fun a b ↦ a.div b
after unfolding to
  q.div r
-/
#guard_msgs in
#well_defined_at q / r

-- `Fin` subtraction wraps around (a questionable tag, see `Archive/Questionable/Core.md`).
/--
info: i - j is well defined if
  j ≤ i
by the pattern
  fun {n} a b ↦ a.sub b
after unfolding to
  i.sub j
-/
#guard_msgs in
#well_defined_at i - j

-- `!` operations panic with the value `default`.
/--
info: l.head! is well defined if
  l ≠ []
by the pattern
  fun {α} [Inhabited α] l ↦ l.head!
-/
#guard_msgs in
#well_defined_at l.head!

/--
info: s.toNat! is well defined if
  s.isNat = true
by the pattern
  fun s ↦ s.toNat!
-/
#guard_msgs in
#well_defined_at s.toNat!

end

-- `panic!` expands to `panicWithPos`, whose condition is `False`; the obligation keeps the
-- condition of its branch.
theorem panic_branch (n : Nat) : (if n = 0 then (panic! "zero" : Nat) else n) ≥ 0 :=
  Nat.zero_le _

/--
info: well-definedness obligations of 'panic_branch':
  ✗ ∀ (n : Nat), n = 0 → False
-/
#guard_msgs in
#well_defined_obligations panic_branch

-- Obligations of `xs[i]!` and `-` are discharged from the hypotheses.
theorem head_add_pred (l : List Nat) (h : l ≠ []) :
    l[0]! + l.length - 1 = l[0]! + (l.length - 1) := by
  have : 0 < l.length := List.length_pos_iff.mpr h
  omega

/--
info: well-definedness obligations of 'head_add_pred':
  ✓ ∀ (l : List Nat), l ≠ [] → 0 < l.length
  ✓ ∀ (l : List Nat), l ≠ [] → 1 ≤ l[0]! + l.length
  ✓ ∀ (l : List Nat), l ≠ [] → 1 ≤ l.length
-/
#guard_msgs in
#well_defined_obligations head_add_pred

/-! ## Tags of Batteries in `WellDefinedOldMathlib.Core` -/

section
variable (l : List Nat) (i j : Nat)

/--
info: l.max! is well defined if
  l ≠ []
by the pattern
  fun {α} [Inhabited α] [Max α] xs ↦ xs.max!
-/
#guard_msgs in
#well_defined_at l.max!

/--
info: l.swap i j is well defined if
  i < l.length
  j < l.length
by the pattern
  fun {α} l i j ↦ l.swap i j
-/
#guard_msgs in
#well_defined_at l.swap i j

end
