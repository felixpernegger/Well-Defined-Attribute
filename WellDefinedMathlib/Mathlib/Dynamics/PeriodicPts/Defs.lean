module

public import Mathlib.Dynamics.PeriodicPts.Defs
import all Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Data.PNat.Notation

/-!
# Well-definedness tags for `Mathlib.Dynamics.PeriodicPts.Defs`

Mirror of `Mathlib.Dynamics.PeriodicPts.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Dynamics.PeriodicPts.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Function.IsPeriodicPt.{u_1} {α : Type u_1} (f : α → α) (n : ℕ) (x : α) : Prop
--|   A point `x` is a periodic point of `f : α → α` of period `n` if `f^[n] x = x`. Note that we do
--|   not require `0 < n` in this definition. Many theorems about periodic points need this
--|   assumption.
-- total

--| def Function.ptsOfPeriod.{u_1} {α : Type u_1} (f : α → α) (n : ℕ) : Set α
--|   The set of periodic points of a given (possibly non-minimal) period.
-- total

--| def Function.periodicPts.{u_1} {α : Type u_1} (f : α → α) : Set α
--|   The set of periodic points of a map `f : α → α`.
-- total

--| def Function.minimalPeriod.{u_1} {α : Type u_1} (f : α → α) (x : α) : ℕ
--|   Minimal period of a point `x` under an endomorphism `f`. If `x` is not a periodic point of
--|   `f`, then `minimalPeriod f x = 0`.
-- Questionable: `minimalPeriod f x = 0` for non-periodic `x` is documented (as
-- `orderOf`).
declare_well_defined {α : Type*} (f : α → α) (x : α) :
  Function.minimalPeriod f x if x ∈ Function.periodicPts f

--| def Function.periodicOrbit.{u_1} {α : Type u_1} (f : α → α) (x : α) : Cycle α
--|   The orbit of a periodic point `x` of `f` is the cycle `[x, f x, f (f x), ...]`. Its length is
--|   the minimal period of `x`.
--|
--|   If `x` is not a periodic point, then this is the empty (aka nil) cycle.
-- Questionable: the empty cycle for non-periodic `x` is documented, but the
-- orbit of such a point is infinite (it inherits the junk `minimalPeriod f x = 0`).
declare_well_defined {α : Type*} (f : α → α) (x : α) :
  Function.periodicOrbit f x if x ∈ Function.periodicPts f

--| def MulAction.period.{u, v} {α : Type v} {M : Type u} [Monoid M] [MulAction M α] (m : M)
--|    (a : α) : ℕ
--|   The period of a multiplicative action of `g` on `a` is the smallest positive `n` such that `g
--|   ^ n • a = a`, or `0` if such an `n` does not exist.
-- Questionable: `0` if no positive `n` with `m ^ n • a = a` exists is
-- documented (as `orderOf`).
declare_well_defined {α M : Type*} [Monoid M] [MulAction M α] (m : M) (a : α) :
  MulAction.period m a if ∃ n > 0, m ^ n • a = a by
  · obtain ⟨n, hn, h⟩ := h_wd
    exact ⟨n, hn, by simpa [Function.IsPeriodicPt, Function.IsFixedPt, smul_iterate_apply] using h⟩

--| def AddAction.period.{u, v} {α : Type v} {M : Type u} [AddMonoid M] [AddAction M α]
--|    (m : M) (a : α) : ℕ
--|   The period of an additive action of `g` on `a` is the smallest positive `n` such that `(n • g)
--|   +ᵥ a = a`, or `0` if such an `n` does not exist.
-- Questionable: `0` if no positive `n` with `n • m +ᵥ a = a` exists is
-- documented (as `addOrderOf`).
declare_well_defined {α M : Type*} [AddMonoid M] [AddAction M α] (m : M) (a : α) :
  AddAction.period m a if ∃ n > 0, n • m +ᵥ a = a by
  · obtain ⟨n, hn, h⟩ := h_wd
    exact ⟨n, hn, by simpa [Function.IsPeriodicPt, Function.IsFixedPt, vadd_iterate_apply] using h⟩

/-! ## Tags of operations not declared in this module -/
