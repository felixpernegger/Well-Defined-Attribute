module

public import Mathlib.Data.ENat.Lattice
import all Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.WithZero
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.ENat.Basic
public import WellDefinedMathlib.Mathlib.Data.Finset.Max
public import WellDefinedMathlib.Mathlib.Data.Finset.Powerset
public import WellDefinedMathlib.Mathlib.Order.Interval.Multiset
public import WellDefinedMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Data.ENat.Lattice`

Mirror of `Mathlib.Data.ENat.Lattice` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.ENat.Lattice`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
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

--| instance instCompleteLinearOrderWithBotENat : CompleteLinearOrder (WithBot ℕ∞)
-- total

/-! ## Tags of operations not declared in this module -/
