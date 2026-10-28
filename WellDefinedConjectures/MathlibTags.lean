import WellDefined
import Mathlib

/-!
# Well-definedness tags for Mathlib definitions

This file collects the well-definedness conditions for Mathlib definitions (e.g. `-` and `/` on
`ℕ`, `Nat.minFac`, …) used by the conjectures in `WellDefinedConjectures.NumberTheory`, as
`declare_well_defined (x : α) … : f x … if [...]` patterns.
(`@[well_defined if ...]` is only available for declarations of the current module.)

## Current procedure.

Be quite restrictive to what counts as well defined.
General rule:
If from the docstring it is not explicitly mentioned how edge cases are defined; tag it.

We do not tag hypothesis which are "almost ever used", like T2 for manifolds.

When it doubt: Tag. If it is not obviously a junk value / abit questionable: Write comment.

-/

universe u v

variable {α : Type u} {β : Type v}

open WellDefined

/-- Simple side conditions that `grind` misses (casts, positivity, membership); `grind` is still
tried if these fail. -/
macro_rules
  | `(tactic| wd_discharger) =>
    `(tactic| first | positivity | (intros; positivity) | (simp_all; done) | (norm_num at *; done))

declare_well_defined [DivisionRing α] (a b : α) : a / b if [b ≠ 0]

declare_well_defined (a b : ℕ) : a / b if [b ∣ a, b ≠ 0]

declare_well_defined (a b : ℕ) : a - b if b ≤ a

declare_well_defined (a b : ℤ) : a / b if [b ∣ a, b ≠ 0]

declare_well_defined (n : ℕ) : Nat.minFac n if [n ≠ 1]

declare_well_defined [ConditionallyCompleteLinearOrderBot α] (s : Set α) :
  sSup s if [s.Nonempty, BddAbove s]

declare_well_defined [ConditionallyCompleteLinearOrderBot α] (s : Set α) :
  sInf s if [s.Nonempty, BddBelow s]

declare_well_defined (s : Set ℝ) : sSup s if [s.Nonempty, BddAbove s]

declare_well_defined (s : Set ℝ) : sInf s if [s.Nonempty, BddBelow s]

declare_well_defined (n : ℕ) : Nat.divisors n if n ≠ 0

-- the docstring should be fixed on properDivisors
declare_well_defined (n : ℕ) : Nat.properDivisors n if n ≠ 0

-- The conditions of these are those of their bodies (`#well_defined_obligations` lists them).
-- TODO: decide whether predicates should get conditions at all (`Nat.Abundant 0` is false, not
-- junk; see the open design questions in `Archive/AUDIT.md` §4).
declare_well_defined (n : ℕ) : Nat.Pseudoperfect n if []

declare_well_defined (n : ℕ) : Nat.Abundant n if n ≠ 0

declare_well_defined (n : ℕ) : Nat.Weird n if n ≠ 0

declare_well_defined (p : ℕ → Prop) (n : ℕ) : Nat.nth p n if
  n < Set.encard (Set.ofPred p)

declare_well_defined [AddCommMonoid α] [TopologicalSpace α] (f : β → α) : tsum f if Summable f

declare_well_defined (n : ℕ) : ArithmeticFunction.cardDistinctFactors n if n ≠ 0
