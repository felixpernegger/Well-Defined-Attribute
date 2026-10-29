module

public import Mathlib.RingTheory.Jacobson.Radical
import all Mathlib.RingTheory.Jacobson.Radical
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.FreeGroup.Basic
public import WellDefinedMathlib.Mathlib.RingTheory.Ideal.Maps

/-!
# Well-definedness tags for `Mathlib.RingTheory.Jacobson.Radical`

Mirror of `Mathlib.RingTheory.Jacobson.Radical` (see `scripts/mirror.py`). The imports and the
`--|` lines (a checklist of the declarations of `Mathlib.RingTheory.Jacobson.Radical`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Module.jacobson.{u_1, u_3} (R : Type u_1) (M : Type u_3) [Ring R] [AddCommGroup M]
--|    [Module R M] : Submodule R M
--|   The Jacobson radical of an `R`-module `M` is the infimum of all maximal submodules in `M`.
-- total

--| abbrev Ring.jacobson.{u_1} (R : Type u_1) [Ring R] : Ideal R
--|   The Jacobson radical of a ring `R` is the Jacobson radical of `R` as an `R`-module.
-- total

/-! ## Tags of operations not declared in this module -/
