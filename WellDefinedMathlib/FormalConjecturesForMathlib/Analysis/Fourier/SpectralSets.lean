module

public import FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets
import all FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.Calculus.Deriv.Basic
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Hadamard
public import WellDefinedMathlib.Mathlib.LinearAlgebra.Trace
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.IntegrableOn
public import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets`

Mirror of `FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets` (see `scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def translateSet {d : ℕ} (Ω : Set (Fin d → ℝ)) (t : Fin d → ℝ) : Set (Fin d → ℝ)
--|   The translate of a set `Ω` by a vector `t`.
-- total

--| def exponentialCharacter {d : ℕ} (ξ x : Fin d → ℝ) : ℂ
--|   The exponential character `x ↦ exp(2π i ⟪ξ, x⟫)`.
-- total

--| def spectralPair {d : ℕ} (Ω Λ : Set (Fin d → ℝ)) : Prop
--|   (Ω, Λ) is called a spectral pair if Ω is a (Lebesgue) measurable set of positive finite
--|   measure and Λ is a spectrum for Ω, i.e. a set Λ of frequencies such that the associated
--|   exponential characters form an orthogonal basis of L^2(Ω).
--|
--|   The positivity requirement matters: if Ω is a null set then L^2(Ω) is the zero space and every
--|   Λ would vacuously be a spectrum.
-- total

--| def isSpectral {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop
--|   A set is spectral if it belongs to a spectral pair.
-- total

--| def tilesByTranslation {d : ℕ} (Ω : Set (Fin d → ℝ)) : Prop
--|   A set Ω tiles ℝ^d by translation if there exists a set T of translation vectors such that the
--|   translates of Ω by T cover ℝ^d without overlap.
-- total

/-! ## Tags of operations not declared in this module -/
