import FormalConjecturesForMathlib.Combinatorics.Additive.Coset
import WellDefinedMathlib.Core
import WellDefinedMathlib.Mathlib.Algebra.Homology.EulerCharacteristic
import WellDefinedMathlib.Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import WellDefinedMathlib.Mathlib.Algebra.Homology.TotalComplex
import WellDefinedMathlib.Mathlib.Algebra.Lie.Nilpotent
import WellDefinedMathlib.Mathlib.Algebra.Lie.SerreConstruction
import WellDefinedMathlib.Mathlib.Algebra.LinearRecurrence
import WellDefinedMathlib.Mathlib.Algebra.Module.LinearMap.Index
import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Div
import WellDefinedMathlib.Mathlib.Algebra.Order.Ring.StandardPart
import WellDefinedMathlib.Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import WellDefinedMathlib.Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import WellDefinedMathlib.Mathlib.AlgebraicGeometry.Modules.Presheaf
import WellDefinedMathlib.Mathlib.AlgebraicGeometry.OrderOfVanishing
import WellDefinedMathlib.Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import WellDefinedMathlib.Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import WellDefinedMathlib.Mathlib.Analysis.Calculus.Gradient.Basic
import WellDefinedMathlib.Mathlib.Analysis.Convex.DoublyStochasticMatrix
import WellDefinedMathlib.Mathlib.Analysis.InnerProductSpace.LinearPMap
import WellDefinedMathlib.Mathlib.Analysis.Meromorphic.TrailingCoefficient
import WellDefinedMathlib.Mathlib.Analysis.Normed.Algebra.Logarithm
import WellDefinedMathlib.Mathlib.Analysis.RCLike.Inner
import WellDefinedMathlib.Mathlib.Analysis.Real.OfDigits
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Arcosh
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import WellDefinedMathlib.Mathlib.CategoryTheory.Sites.Over
import WellDefinedMathlib.Mathlib.Combinatorics.Configuration
import WellDefinedMathlib.Mathlib.Combinatorics.Schnirelmann
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Girth
import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import WellDefinedMathlib.Mathlib.Data.Holor
import WellDefinedMathlib.Mathlib.Data.List.Intervals
import WellDefinedMathlib.Mathlib.Data.Nat.Fib.Basic
import WellDefinedMathlib.Mathlib.Data.Nat.MaxPrimeFac
import WellDefinedMathlib.Mathlib.Dynamics.Newton
import WellDefinedMathlib.Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import WellDefinedMathlib.Mathlib.Geometry.Manifold.VectorField.LieBracket
import WellDefinedMathlib.Mathlib.GroupTheory.Nilpotent
import WellDefinedMathlib.Mathlib.GroupTheory.SpecificGroups.Alternating
import WellDefinedMathlib.Mathlib.InformationTheory.Hamming
import WellDefinedMathlib.Mathlib.InformationTheory.KullbackLeibler.Basic
import WellDefinedMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import WellDefinedMathlib.Mathlib.LinearAlgebra.Matrix.Permanent
import WellDefinedMathlib.Mathlib.LinearAlgebra.RootSystem.Chain
import WellDefinedMathlib.Mathlib.MeasureTheory.Function.ConditionalLExpectation
import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CircleAverage
import WellDefinedMathlib.Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import WellDefinedMathlib.Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.Prod
import WellDefinedMathlib.Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import WellDefinedMathlib.Mathlib.ModelTheory.Algebra.Ring.Basic
import WellDefinedMathlib.Mathlib.ModelTheory.Order
import WellDefinedMathlib.Mathlib.NumberTheory.Bernoulli
import WellDefinedMathlib.Mathlib.NumberTheory.FactorisationProperties
import WellDefinedMathlib.Mathlib.NumberTheory.Harmonic.EulerMascheroni
import WellDefinedMathlib.Mathlib.NumberTheory.Height.NumberField
import WellDefinedMathlib.Mathlib.NumberTheory.LSeries.DirichletContinuation
import WellDefinedMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import WellDefinedMathlib.Mathlib.NumberTheory.LucasLehmer
import WellDefinedMathlib.Mathlib.NumberTheory.NumberField.DedekindZeta
import WellDefinedMathlib.Mathlib.NumberTheory.NumberField.DirichletDensity
import WellDefinedMathlib.Mathlib.NumberTheory.Primorial
import WellDefinedMathlib.Mathlib.Order.Height
import WellDefinedMathlib.Mathlib.Order.Types.Defs
import WellDefinedMathlib.Mathlib.Probability.CDF
import WellDefinedMathlib.Mathlib.Probability.CondVar
import WellDefinedMathlib.Mathlib.Probability.Decision.Risk.Defs
import WellDefinedMathlib.Mathlib.Probability.Distributions.Gaussian.Real
import WellDefinedMathlib.Mathlib.Probability.Distributions.Uniform
import WellDefinedMathlib.Mathlib.Probability.Moments.CovarianceBilin
import WellDefinedMathlib.Mathlib.Probability.ProductMeasure
import WellDefinedMathlib.Mathlib.RingTheory.HahnSeries.Summable
import WellDefinedMathlib.Mathlib.RingTheory.KrullDimension.Module
import WellDefinedMathlib.Mathlib.RingTheory.Nilpotent.Exp
import WellDefinedMathlib.Mathlib.Topology.ContinuousMap.Interval
import WellDefinedMathlib.Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.Coset`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.Coset` (see `Archive/scripts/mirror.py`).
The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Additive.Coset`) are generated; everything else is edited
by hand. A tag goes below the checklist entry of its head.
-/

open WellDefined

--| def maxCosetDim.{u_1, u_2} (K : Type u_1) (V : Type u_2) [DivisionRing K] [AddCommGroup V]
--|    [Module K V] [FiniteDimensional K V] (A : Set V) : ℕ
-- `sSup` of a set containing `0` (from `⊥ ⊆ A`) and bounded by `finrank K V`
-- (`FiniteDimensional K V` is an argument).
-- total

/-! ## Tags of operations not declared in this module -/
