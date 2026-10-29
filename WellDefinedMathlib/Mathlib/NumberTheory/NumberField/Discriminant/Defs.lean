module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import all Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.RingTheory.Discriminant
public import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Basic

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.Discriminant.Defs`

Mirror of `Mathlib.NumberTheory.NumberField.Discriminant.Defs` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.NumberField.Discriminant.Defs`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev NumberField.discr.{u_1} (K : Type u_1) [Field K] [NumberField K] : ℤ
--|   The absolute discriminant of a number field.
-- total

/-! ## Tags of operations not declared in this module -/
