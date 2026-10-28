import Mathlib.Data.ENat.Lattice
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.GroupWithZero.WithZero
import WellDefinedOldMathlib.Mathlib.Algebra.Ring.Hom.Defs
import WellDefinedOldMathlib.Mathlib.Data.ENat.Basic
import WellDefinedOldMathlib.Mathlib.Data.Finset.Max
import WellDefinedOldMathlib.Mathlib.Data.Finset.Powerset
import WellDefinedOldMathlib.Mathlib.Order.Interval.Multiset
import WellDefinedOldMathlib.Mathlib.Order.SuccPred.Basic

/-!
# Well-definedness tags for `Mathlib.Data.ENat.Lattice`

Mirror of `Mathlib.Data.ENat.Lattice` (see `Archive/scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.ENat.Lattice`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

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
