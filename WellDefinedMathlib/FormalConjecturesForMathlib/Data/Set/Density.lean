module

public import FormalConjecturesForMathlib.Data.Set.Density
import all FormalConjecturesForMathlib.Data.Set.Density
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
public import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Data.Set.Density`

Mirror of `FormalConjecturesForMathlib.Data.Set.Density` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Data.Set.Density`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev Set.partialDensity.{u_1} {β : Type u_1} [Preorder β] [LocallyFiniteOrderBot β]
--|    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ
--|   Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are
--|   finite, we define the partial density of `S` (relative to a set `A`) to be the proportion of
--|   elements in `{x ∈ A | x < b}` that lie in `S ∩ A`.
--|
--|   This definition was inspired from https://github.com/b-mehta/unit-fractions
-- `0 / 0 = 0` if no element of `A` lies below `b` (no proportion to take).
declare_well_defined {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] (S A : Set β)
    (b : β) :
  S.partialDensity A b if (A ∩ Set.Iio b).Nonempty by
  · exact (Set.finite_Iio b).subset fun _ hx => hx.2
  · exact (Set.finite_Iio b).subset fun _ hx => hx.2
  · exact Nat.cast_ne_zero.2
      ((Set.ncard_pos ((Set.finite_Iio b).subset fun _ hx => hx.2)).2 h_wd).ne'

--| def Set.upperDensity.{u_1} {β : Type u_1} [Preorder β] [LocallyFiniteOrderBot β]
--|    (S : Set β) (A : Set β := Set.univ) : ℝ
--|   Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the
--|   upper density of `S` (relative to a set `A`) to be the limsup of the partial densities of `S`
--|   (relative to `A`) for `b → ∞`.
-- `limsup` in `ℝ` along `atTop`: junk `0` if `atTop = ⊥` (empty or undirected `β`), and the
-- partial densities are `0 / 0 = 0` while `A` has no element below `b` (all of them for
-- `A = ∅`). Sufficient; in `ℕ` it amounts to `A.Nonempty`.
declare_well_defined {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] (S A : Set β) :
  S.upperDensity A if [(Filter.atTop : Filter β).NeBot,
    ∀ᶠ b in Filter.atTop, (A ∩ Set.Iio b).Nonempty] by
  · exact Filter.isBoundedUnder_of ⟨1, fun b => Set.partialDensity_le_one S A b⟩
  · exact (Filter.isBoundedUnder_of (u := fun b => S.partialDensity A b) (r := (· ≥ ·))
      ⟨0, fun b => by unfold Set.partialDensity; positivity⟩).isCoboundedUnder_flip

--| def Set.lowerDensity.{u_1} {β : Type u_1} [Preorder β] [LocallyFiniteOrderBot β]
--|    (S : Set β) (A : Set β := Set.univ) : ℝ
--|   Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the
--|   lower density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
--|   (relative to `A`) for `b → ∞`.
-- As `upperDensity` (`liminf`).
declare_well_defined {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] (S A : Set β) :
  S.lowerDensity A if [(Filter.atTop : Filter β).NeBot,
    ∀ᶠ b in Filter.atTop, (A ∩ Set.Iio b).Nonempty] by
  · exact Filter.isBoundedUnder_of ⟨0, fun b => by unfold Set.partialDensity; positivity⟩
  · exact (Filter.isBoundedUnder_of (u := fun b => S.partialDensity A b) (r := (· ≤ ·))
      ⟨1, fun b => Set.partialDensity_le_one S A b⟩).isCoboundedUnder_flip

--| def Set.HasDensity.{u_1} {β : Type u_1} [Preorder β] [LocallyFiniteOrderBot β] (S : Set β)
--|    (α : ℝ) (A : Set β := Set.univ) : Prop
--|   A set `S` in an order `β` where all intervals bounded above are finite is said to have density
--|   `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n` in `A` tends to
--|   `α` as `n → ∞`.
--|
--|   When `β = ℕ` this by default defines the natural density of a set (i.e., relative to all of
--|   `ℕ`).
-- total

--| def Set.HasPosDensity.{u_1} {β : Type u_1} [Preorder β] [LocallyFiniteOrderBot β]
--|    (S : Set β) (A : Set β := Set.univ) : Prop
--|   A set `S` in an order `β` where all intervals bounded above are finite is said to have
--|   positive density (relative to a set `A`) if there exists a positive `α : ℝ` such that `S` has
--|   density `α` (relative to a set `A`).
-- total

--| def Set.intPartialDensity (S : Set ℤ) (N : ℕ) : ℝ
--|   The two-sided partial natural density of a set of integers, counted inside the interval `[-N,
--|   N]`.
-- The denominator `2N + 1` is positive.
-- total

--| def Set.HasIntDensity (S : Set ℤ) (α : ℝ) : Prop
--|   A set of integers has two-sided natural density `α`.
-- total

--| def Set.HasLogDensity (A : Set ℕ) (d : ℝ) : Prop
--|   A set `A` of natural numbers has logarithmic density `d` if the sequence $(1 / \log n) \cdot
--|   \sum_{k \in A, k \le n} (1/k)$ converges to `d`. Logarithmic density is a weaker notion than
--|   natural density: if a set has natural density `d`, then it also has logarithmic density `d`
--|   (see `Set.HasDensity.hasLogDensity`), but the converse is false.
-- total

/-! ## Tags of operations not declared in this module -/
