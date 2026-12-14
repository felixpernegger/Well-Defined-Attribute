module

public import Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Image
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Data.ENat.Lattice`

The tags that can first be stated in `Mathlib.Data.ENat.Lattice` (see `scripts/mirror.py`). The
imports and the `--|` lines (the signature and the docstring of the declaration tagged below them)
are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

--| instance instCompleteLinearOrderENat : CompleteLinearOrder ℕ∞
-- Overtagging fix: `ℕ∞` is a complete lattice: `sSup`, `sInf`, `iSup` and `iInf` of all sets and families are
-- meaningful (`sSup ∅ = ⊥`), so the generic conditionally-complete tags do not apply.
declare_well_defined (s : Set ℕ∞) : sSup s if []
declare_well_defined (s : Set ℕ∞) : sInf s if []
declare_well_defined {ι : Sort*} (f : ι → ℕ∞) : iSup f if []
declare_well_defined {ι : Sort*} (f : ι → ℕ∞) : iInf f if []

/-! ## Tags of operations not declared in this module -/
