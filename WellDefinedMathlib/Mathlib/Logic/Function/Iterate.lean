module

public import Mathlib.Logic.Function.Iterate
import all Mathlib.Logic.Function.Iterate
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Function.Basic

/-!
# Well-definedness tags for `Mathlib.Logic.Function.Iterate`

Mirror of `Mathlib.Logic.Function.Iterate` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.Logic.Function.Iterate`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Nat.iterate.{u} {α : Sort u} (op : α → α) : ℕ → α → α
--|   Iterate a function.
/-- `Nat.iterate` without well-definedness conditions, to state the conditions of `Nat.iterate`
(with `f^[i] x` there, checking the conditions would recurse forever, although `f^[i] x` is only
needed when `f` is defined at `x, …, f^[i - 1] x`, which the conditions assume for smaller `i`). -/
abbrev WellDefined.rawIterate {α : Type*} (f : α → α) (k : ℕ) (x : α) : α := f^[k] x

-- `rawIterate` is not checked (otherwise its argument `f` would have to be well defined
-- everywhere): the vacuous `DefinedAt` condition exempts `f`.
-- trusted: delegation, the vacuous condition `∀ y ∈ ∅, DefinedAt (f y)` does not show `DefinedAt (f
-- a)` that the body needs
declare_well_defined trusted {α : Type*} (f : α → α) (k : ℕ) (x : α) :
  rawIterate f k x if ∀ y ∈ (∅ : Set α), DefinedAt (f y)

-- `f^[k] x` only evaluates `f` at `x, f x, …, f^[k - 1] x`.
-- trusted: delegation, the conditions `DefinedAt (f (rawIterate f i x))` are not shown by the body,
-- which unfolds to `DefinedAt (f a)` for arbitrary `a`
declare_well_defined trusted {α : Type*} (f : α → α) (k : ℕ) (x : α) :
  f^[k] x if ∀ i < k, DefinedAt (f (rawIterate f i x))

--| def Function.Iterate.rec.{u, u_1} {α : Type u} (motive : α → Sort u_1) {a : α}
--|    (arg : motive a) {f : α → α} (app : (a : α) → motive a → motive (f a)) (n : ℕ) :
--|    motive (f^[n] a)
--|   A recursor for the iterate of a function.
-- total

/-! ## Tags of operations not declared in this module -/
