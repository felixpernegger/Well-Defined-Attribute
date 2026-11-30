module

public import Mathlib.Analysis.Asymptotics.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Expect
public import WellDefinedMathlib.Mathlib.Algebra.BigOperators.Finsupp.Basic
public import WellDefinedMathlib.Mathlib.Data.EReal.Basic
public import WellDefinedMathlib.Mathlib.Data.Fin.VecNotation
public import WellDefinedMathlib.Mathlib.Order.Filter.Cofinite
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic
public import WellDefinedMathlib.Mathlib.Order.UpperLower.Closure
public import WellDefinedMathlib.Mathlib.Topology.Defs.Filter

/-!
# Well-definedness tags for `Mathlib.Analysis.Asymptotics.Defs`

Mirror of `Mathlib.Analysis.Asymptotics.Defs` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.Analysis.Asymptotics.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Asymptotics.IsBigOWith.{u_5, u_6, u_7} {α : Type u_5} {E : Type u_6} {F : Type u_7}
--|    [Norm E] [Norm F] (c : ℝ) (l : Filter α) (f : α → E) (g : α → F) : Prop
--|   This version of the Landau notation `IsBigOWith C l f g` where `f` and `g` are two functions
--|   on a type `α` and `l` is a filter on `α`, means that eventually for `l`, `‖f‖` is bounded by
--|   `C * ‖g‖`. In other words, `‖f‖ / ‖g‖` is eventually bounded by `C`, modulo division by zero
--|   issues that are avoided by this definition. Probably you want to use `IsBigO` instead of this
--|   relation.
-- Only depends on `f` and `g` eventually along `l` (`IsBigO.congr'` and friends).
-- trusted: delegation, the eventual `DefinedAt` conditions are not shown by the body (needs
-- `DefinedAt` of `f` and `g` everywhere)
declare_well_defined trusted {α E F : Type*} [Norm E] [Norm F] (c : ℝ) (l : Filter α) (f : α → E)
    (g : α → F) :
  Asymptotics.IsBigOWith c l f g if [∀ᶠ x in l, DefinedAt (f x), ∀ᶠ x in l, DefinedAt (g x)]

--| def Asymptotics.IsBigO.{u_5, u_6, u_7} {α : Type u_5} {E : Type u_6} {F : Type u_7}
--|    [Norm E] [Norm F] (l : Filter α) (f : α → E) (g : α → F) : Prop
--|   The Landau notation `f =O[l] g` where `f` and `g` are two functions on a type `α` and `l` is a
--|   filter on `α`, means that eventually for `l`, `‖f‖` is bounded by a constant multiple of
--|   `‖g‖`. In other words, `‖f‖ / ‖g‖` is eventually bounded, modulo division by zero issues that
--|   are avoided by this definition.
-- Only depends on `f` and `g` eventually along `l` (`IsBigO.congr'` and friends).
-- trusted: delegation, the eventual `DefinedAt` conditions are not shown by the body (needs
-- `DefinedAt` of `f` and `g` everywhere)
declare_well_defined trusted {α E F : Type*} [Norm E] [Norm F] (l : Filter α) (f : α → E)
    (g : α → F) :
  Asymptotics.IsBigO l f g if [∀ᶠ x in l, DefinedAt (f x), ∀ᶠ x in l, DefinedAt (g x)]

--| def Asymptotics.IsTheta.{u_1, u_2, u_3} {α : Type u_1} {E : Type u_2} {F : Type u_3}
--|    [Norm E] [Norm F] (l : Filter α) (f : α → E) (g : α → F) : Prop
--|   We say that `f` is `Θ(g)` along a filter `l` (notation: `f =Θ[l] g`) if `f =O[l] g` and `g
--|   =O[l] f`.
-- Only depends on `f` and `g` eventually along `l` (`IsBigO.congr'` and friends).
declare_well_defined {α E F : Type*} [Norm E] [Norm F] (l : Filter α) (f : α → E)
    (g : α → F) :
  Asymptotics.IsTheta l f g if [∀ᶠ x in l, DefinedAt (f x), ∀ᶠ x in l, DefinedAt (g x)] by
  -- The delegations hold where `f` and `g` are defined everywhere.
  all_goals exact Filter.Eventually.of_forall fun _ => trivial

--| def Asymptotics.IsLittleO.{u_5, u_6, u_7} {α : Type u_5} {E : Type u_6} {F : Type u_7}
--|    [Norm E] [Norm F] (l : Filter α) (f : α → E) (g : α → F) : Prop
--|   The Landau notation `f =o[l] g` where `f` and `g` are two functions on a type `α` and `l` is a
--|   filter on `α`, means that eventually for `l`, `‖f‖` is bounded by an arbitrarily small
--|   constant multiple of `‖g‖`. In other words, `‖f‖ / ‖g‖` tends to `0` along `l`, modulo
--|   division by zero issues that are avoided by this definition.
-- Only depends on `f` and `g` eventually along `l` (`IsBigO.congr'` and friends).
-- trusted: delegation, the eventual `DefinedAt` conditions are not shown by the body (needs
-- `DefinedAt` of `f` and `g` everywhere)
declare_well_defined trusted {α E F : Type*} [Norm E] [Norm F] (l : Filter α) (f : α → E)
    (g : α → F) :
  Asymptotics.IsLittleO l f g if [∀ᶠ x in l, DefinedAt (f x), ∀ᶠ x in l, DefinedAt (g x)]

/-! ## Tags of operations not declared in this module -/
