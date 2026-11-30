module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Log.Base
public import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleIntegral
public import WellDefinedMathlib.Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Inertia
public import WellDefinedMathlib.Mathlib.RingTheory.RamificationInertia.Ramification
public import WellDefinedMathlib.Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import WellDefinedMathlib.Mathlib.SetTheory.Cardinal.Continuum

/-!
# Well-definedness tags for `Mathlib.NumberTheory.NumberField.ClassNumber`

Mirror of `Mathlib.NumberTheory.NumberField.ClassNumber` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.NumberTheory.NumberField.ClassNumber`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| instance NumberField.RingOfIntegers.instFintypeClassGroup.{u_1} (K : Type u_1) [Field K]
--|    [NumberField K] : Fintype (ClassGroup (NumberField.RingOfIntegers K))

--| def NumberField.classNumber.{u_1} (K : Type u_1) [Field K] [NumberField K] : ℕ
--|   The class number of a number field is the (finite) cardinality of the class group.
-- total

/-! ## Tags of operations not declared in this module -/
