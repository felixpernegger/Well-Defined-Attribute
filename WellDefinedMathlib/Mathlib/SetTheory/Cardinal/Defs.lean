module

public import Mathlib.SetTheory.Cardinal.Defs
import all Mathlib.SetTheory.Cardinal.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Logic.Equiv.Defs

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Defs`

Mirror of `Mathlib.SetTheory.Cardinal.Defs` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.SetTheory.Cardinal.Defs`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance Cardinal.isEquivalent.{u} : Setoid (Type u)

--| def Cardinal.{u} : Type (u + 1)
--|   `Cardinal.{u}` is the type of cardinal numbers in `Type u`, defined as the quotient of `Type
--|   u` by existence of an equivalence (a bijection with explicit inverse).
-- total

--| def Cardinal.mk.{u} : Type u → Cardinal.{u}
--|   The cardinal number of a type
-- total

--| def Cardinal.outMkEquiv.{v} {α : Type v} : Quotient.out (Cardinal.mk α) ≃ α
--|   The representative of the cardinal of a type is equivalent to the original type.
-- total

--| def Cardinal.map.{u, v} (f : Type u → Type v) (hf : (α β : Type u) → α ≃ β → f α ≃ f β) :
--|    Cardinal.{u} → Cardinal.{v}
--|   Lift a function between `Type*`s to a function between `Cardinal`s.
-- total

--| def Cardinal.map₂.{u, v, w} (f : Type u → Type v → Type w)
--|    (hf : (α β : Type u) → (γ δ : Type v) → α ≃ β → γ ≃ δ → f α γ ≃ f β δ) :
--|    Cardinal.{u} → Cardinal.{v} → Cardinal.{w}
--|   Lift a binary operation `Type* → Type* → Type*` to a binary operation on `Cardinal`s.
-- total

--| def Cardinal.lift.{u, v} (c : Cardinal.{v}) : Cardinal.{max v u}
--|   The universe lift operation on cardinals. You can specify the universes explicitly with
--|   `lift.{u v} : Cardinal.{v} → Cardinal.{max v u}`
-- total

--| instance Cardinal.instZero.{u} : Zero Cardinal.{u}

--| instance Cardinal.instOne.{u} : One Cardinal.{u}

--| instance Cardinal.instAdd.{u} : Add Cardinal.{u}

--| instance Cardinal.instNatCast.{u} : NatCast Cardinal.{u}

--| instance Cardinal.instMul.{u} : Mul Cardinal.{u}

--| instance Cardinal.instPowCardinal.{u} : Pow Cardinal.{u} Cardinal.{u}

--| def Cardinal.sum.{u_1, u_2} {ι : Type u_1} (f : ι → Cardinal.{u_2}) :
--|    Cardinal.{max u_2 u_1}
--|   The indexed sum of cardinals is the cardinality of the indexed disjoint union, i.e. sigma
--|   type.
-- total

--| def Cardinal.prod.{u, u_1} {ι : Type u} (f : ι → Cardinal.{u_1}) : Cardinal.{max u u_1}
--|   The indexed product of cardinals is the cardinality of the Pi type (dependent product).
-- total

--| def Cardinal.aleph0.{u} : Cardinal.{u}
--|   `ℵ₀` is the smallest infinite cardinal.
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `ℵ₀` in identifiers is `aleph0`.
-- total

/-! ## Tags of operations not declared in this module -/
