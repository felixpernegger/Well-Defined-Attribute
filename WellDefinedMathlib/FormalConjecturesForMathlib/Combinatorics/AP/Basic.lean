module

public import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import all FormalConjecturesForMathlib.Combinatorics.AP.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.Set.Card

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.AP.Basic`

Mirror of `FormalConjecturesForMathlib.Combinatorics.AP.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.AP.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Set.IsAPOfLengthWith.{u_1} {α : Type u_1} [AddCommMonoid α] (s : Set α) (l : ℕ∞)
--|    (a d : α) : Prop
--|   A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$ if
--|   $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ if finite, else $S = \{a, a + d, a + 2d, ...\}.
--|   This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite value
--|   `⊤`.
-- total

--| def List.IsAPOfLengthWith.{u_1} {α : Type u_1} [AddCommMonoid α] (s : List α) (l : ℕ)
--|    (a d : α) : Prop
--|   A list version of `Set.IsAPOfLengthWith`. Useful when order preservation is required, for
--|   example when considering images under arbitrary functions.
-- total

--| def Set.IsAPOfLength.{u_1} {α : Type u_1} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop
--|   The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
--|   This predicate does not assert a specific value for the first term or the difference of the
--|   arithmetic progression.
-- total

--| def List.IsAPOfLength.{u_1} {α : Type u_1} [AddCommMonoid α] (s : List α) (l : ℕ) : Prop
--|   A list version of `Set.IsAPOfLength`. Useful when order preservation is required, for example
--|   when considering images under arbitrary functions.
-- total

--| def Set.IsAPOfLengthFree.{u_1} {α : Type u_1} [AddCommMonoid α] (s : Set α) (l : ℕ∞) :
--|    Prop
--|   We say that a set `s` is free of arithmetic progressions of length `l` if `s` contains no non-
--|   trivial arithmetic progressions of length `l`. Written as `Set.IsAPOfLengthFree s l`. -
-- total

--| def Set.IsAPOfLengthFree.maxCard (k N : ℕ) : ℕ
--|   Define the largest possible size of a subset of $\{1, \dots, N\}$ that does not contain any
--|   non-trivial $k$-term arithmetic progression.
-- `sSup` of a nonempty (`∅`) set bounded by `N`.
-- total

--| def Set.ContainsAP.{u_1} {α : Type u_1} [AddCommMonoid α] (A : Set α) (k : ℕ) (d : α) :
--|    Prop
--|   A set `A` contains an arithmetic progression of length `k` with difference `d`.
-- total

--| def ContainsMonoAPofLength.{u_1} {α : Type u_1} [AddCommMonoid α] {κ : Type} [Finite κ]
--|    {M : Set α} (coloring : ↑M → κ) (k : ℕ) : Prop
-- total

--| def HasMonotoneAP.{u_1, u_2} {α : Type u_1} [AddCommMonoid α] {β : Type u_2} [Preorder β]
--|    (f : β → α) (k : ℕ) : Prop
--|   A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
--|   of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
--|   decreasing arithmetic progression of length `k`.
-- total

--| def Finset.maxAPFreeCard.{u_1} {α : Type u_1} [AddCommMonoid α] (k : ℕ) (s : Finset α) : ℕ
--|   Define the largest possible size of a subset of a finset `s` that does not contain any non-
--|   trivial `k`-term arithmetic progression.
-- Finite `sup`; `∅` is always a candidate.
-- total

/-! ## Tags of operations not declared in this module -/
