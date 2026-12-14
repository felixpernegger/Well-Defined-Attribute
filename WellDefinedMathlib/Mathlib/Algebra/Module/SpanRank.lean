module

public import Mathlib.Algebra.Module.SpanRank
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Dimension.Finrank
public import WellDefinedMathlib.Mathlib.Order.Filter.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.Multiplicity
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Well-definedness tags for `Mathlib.Algebra.Module.SpanRank`

The tags that can first be stated in `Mathlib.Algebra.Module.SpanRank` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| def Submodule.spanFinrank.{u, u_1} {R : Type u_1} {M : Type u} [Semiring R]
--|    [AddCommMonoid M] [Module R M] (p : Submodule R M) : ℕ
--|   The minimum cardinality of a generating set of a submodule as a natural number. If no finite
--|   generating set exists, the span rank is defined to be `0`.
-- Questionable: the docstring documents `0` if no finite generating set exists
-- (`spanFinrank_of_not_fg`), as `Module.finrank`.
declare_well_defined {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (p : Submodule R M) :
  Submodule.spanFinrank p if p.FG

/-! ## Tags of operations not declared in this module -/
