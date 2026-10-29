module

public import Mathlib.SetTheory.Cardinal.Aleph
import all Mathlib.SetTheory.Cardinal.Aleph
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.SetTheory.Cardinal.Aleph`

Mirror of `Mathlib.SetTheory.Cardinal.Aleph` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.SetTheory.Cardinal.Aleph`) are generated;
everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Ordinal.IsInitial.{u_1} (o : Ordinal.{u_1}) : Prop
--|   An ordinal is initial when it is the first ordinal with a given cardinality.
--|
--|   This is written as `o.card.ord = o`, i.e. `o` is the smallest ordinal with cardinality
--|   `o.card`.
-- total

--| def Ordinal.isInitialIso.{u_1} : { x // x.IsInitial } ≃o Cardinal.{u_1}
--|   Initial ordinals are order-isomorphic to the cardinals.
-- total

--| def Ordinal.preOmega.{u} : Ordinal.{u} ↪o Ordinal.{u}
--|   The "pre-omega" function gives the initial ordinals listed by their ordinal index. `preOmega n
--|   = n`, `preOmega ω = ω`, `preOmega (ω + 1) = ω₁`, etc.
--|
--|   For the more common omega function skipping over finite ordinals, see `Ordinal.omega`.
-- total

--| def Ordinal.omega.{u_1} : Ordinal.{u_1} ↪o Ordinal.{u_1}
--|   The `omega` function gives the infinite initial ordinals listed by their ordinal index. `omega
--|   0 = ω`, `omega 1 = ω₁` is the first uncountable ordinal, and so on.
--|
--|   This is not to be confused with the first infinite ordinal `Ordinal.omega0`.
--|
--|   For a version including finite ordinals, see `Ordinal.preOmega`.
--|
--|   …
-- total

--| def Cardinal.preAleph.{u} : Ordinal.{u} ≃o Cardinal.{u}
--|   The "pre-aleph" function gives the cardinals listed by their ordinal index. `preAleph n = n`,
--|   `preAleph ω = ℵ₀`, `preAleph (ω + 1) = succ ℵ₀`, etc.
--|
--|   For the more common aleph function skipping over finite cardinals, see `Cardinal.aleph`.
-- total

--| def Cardinal.aleph.{u_1} : Ordinal.{u_1} ↪o Cardinal.{u_1}
--|   The `aleph` function gives the infinite cardinals listed by their ordinal index. `aleph 0 =
--|   ℵ₀`, `aleph 1 = succ ℵ₀` is the first uncountable cardinal, and so on.
--|
--|   For a version including finite cardinals, see `Cardinal.preAleph`.
--|
--|   Conventions for notations in identifiers:
--|
--|   * The recommended spelling of `ℵ_` in identifiers is `aleph`.
-- total

--| def Cardinal.preBeth.{u} (o : Ordinal.{u}) : Cardinal.{u}
--|   The "pre-beth" function is defined so that `preBeth o` is the supremum of `2 ^ preBeth a` for
--|   `a < o`. This implies `beth 0 = 0`, `beth (succ o) = 2 ^ beth o`, and that for a limit ordinal
--|   `o`, `beth o` is the supremum of `beth a` for `a < o`.
--|
--|   For the usual function starting at `ℵ₀`, see `Cardinal.beth`.
-- The supremum is over a small family, hence bounded; `preBeth 0 = 0` is
-- the supremum of nothing.
-- total

--| def Cardinal.beth.{u} (o : Ordinal.{u}) : Cardinal.{u}
--|   The Beth function is defined so that `beth 0 = ℵ₀`, `beth (succ o) = 2 ^ beth o`, and that for
--|   a limit ordinal `o`, `beth o` is the supremum of `beth a` for `a < o`.
--|
--|   Assuming the generalized continuum hypothesis, which is undecidable in ZFC, we have `ℶ_ o = ℵ_
--|   o` for all ordinals.
--|
--|   For a version which starts at zero, see `Cardinal.preBeth`.
-- total

/-! ## Tags of operations not declared in this module -/
