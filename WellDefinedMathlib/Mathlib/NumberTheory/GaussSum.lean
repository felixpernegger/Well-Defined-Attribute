module

public import Mathlib.NumberTheory.GaussSum
import all Mathlib.NumberTheory.GaussSum
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Convex.Hull
public import WellDefinedMathlib.Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.GaussSum`

Mirror of `Mathlib.NumberTheory.GaussSum` (see `scripts/mirror.py`). The imports and the `--|`
lines (a checklist of the declarations of `Mathlib.NumberTheory.GaussSum`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def gaussSum.{u, v} {R : Type u} [CommRing R] [Fintype R] {R' : Type v} [CommRing R']
--|    (χ : MulChar R R') (ψ : AddChar R R') : R'
--|   Definition of the Gauss sum associated to a multiplicative and an additive character.
-- `∑ a, χ a * ψ a` for any characters; primitivity is only needed for theorems.
-- total

/-! ## Tags of operations not declared in this module -/
