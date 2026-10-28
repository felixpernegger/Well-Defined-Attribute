import Mathlib.NumberTheory.NumberField.ClassNumber
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.Log.Base
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
import WellDefinedOldMathlib.Mathlib.NumberTheory.NumberField.Discriminant.Defs
import WellDefinedOldMathlib.Mathlib.RingTheory.RamificationInertia.Inertia
import WellDefinedOldMathlib.Mathlib.RingTheory.RamificationInertia.Ramification
import WellDefinedOldMathlib.Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import WellDefinedOldMathlib.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.ClassNumber`

Mirror of `Mathlib.NumberTheory.NumberField.ClassNumber` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.NumberField.ClassNumber`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| instance NumberField.RingOfIntegers.instFintypeClassGroup.{u_1} (K : Type u_1) [Field K]
--|    [NumberField K] : Fintype (ClassGroup (NumberField.RingOfIntegers K))

--| def NumberField.classNumber.{u_1} (K : Type u_1) [Field K] [NumberField K] : ℕ
--|   The class number of a number field is the (finite) cardinality of the class group.
-- total

/-! ## Tags of operations not declared in this module -/
