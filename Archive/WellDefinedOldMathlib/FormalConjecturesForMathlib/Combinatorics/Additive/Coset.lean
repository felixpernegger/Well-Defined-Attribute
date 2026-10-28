import FormalConjecturesForMathlib.Combinatorics.Additive.Coset
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.Algebra.Homology.EulerCharacteristic
import WellDefinedOldMathlib.Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import WellDefinedOldMathlib.Mathlib.Algebra.Homology.TotalComplex
import WellDefinedOldMathlib.Mathlib.Algebra.Lie.Nilpotent
import WellDefinedOldMathlib.Mathlib.Algebra.Lie.SerreConstruction
import WellDefinedOldMathlib.Mathlib.Algebra.LinearRecurrence
import WellDefinedOldMathlib.Mathlib.Algebra.Module.LinearMap.Index
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Floor.Div
import WellDefinedOldMathlib.Mathlib.Algebra.Order.Ring.StandardPart
import WellDefinedOldMathlib.Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import WellDefinedOldMathlib.Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import WellDefinedOldMathlib.Mathlib.AlgebraicGeometry.Modules.Presheaf
import WellDefinedOldMathlib.Mathlib.AlgebraicGeometry.OrderOfVanishing
import WellDefinedOldMathlib.Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import WellDefinedOldMathlib.Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import WellDefinedOldMathlib.Mathlib.Analysis.Calculus.Gradient.Basic
import WellDefinedOldMathlib.Mathlib.Analysis.Convex.DoublyStochasticMatrix
import WellDefinedOldMathlib.Mathlib.Analysis.InnerProductSpace.LinearPMap
import WellDefinedOldMathlib.Mathlib.Analysis.Meromorphic.TrailingCoefficient
import WellDefinedOldMathlib.Mathlib.Analysis.Normed.Algebra.Logarithm
import WellDefinedOldMathlib.Mathlib.Analysis.RCLike.Inner
import WellDefinedOldMathlib.Mathlib.Analysis.Real.OfDigits
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.Arcosh
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import WellDefinedOldMathlib.Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import WellDefinedOldMathlib.Mathlib.CategoryTheory.Sites.Over
import WellDefinedOldMathlib.Mathlib.Combinatorics.Configuration
import WellDefinedOldMathlib.Mathlib.Combinatorics.Schnirelmann
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Girth
import WellDefinedOldMathlib.Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import WellDefinedOldMathlib.Mathlib.Data.Holor
import WellDefinedOldMathlib.Mathlib.Data.List.Intervals
import WellDefinedOldMathlib.Mathlib.Data.Nat.Fib.Basic
import WellDefinedOldMathlib.Mathlib.Data.Nat.MaxPrimeFac
import WellDefinedOldMathlib.Mathlib.Dynamics.Newton
import WellDefinedOldMathlib.Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import WellDefinedOldMathlib.Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import WellDefinedOldMathlib.Mathlib.Geometry.Manifold.VectorField.LieBracket
import WellDefinedOldMathlib.Mathlib.GroupTheory.Nilpotent
import WellDefinedOldMathlib.Mathlib.GroupTheory.SpecificGroups.Alternating
import WellDefinedOldMathlib.Mathlib.InformationTheory.Hamming
import WellDefinedOldMathlib.Mathlib.InformationTheory.KullbackLeibler.Basic
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.AffineSpace.Dimension
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.Matrix.Permanent
import WellDefinedOldMathlib.Mathlib.LinearAlgebra.RootSystem.Chain
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Function.ConditionalLExpectation
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Integral.CircleAverage
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import WellDefinedOldMathlib.Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import WellDefinedOldMathlib.Mathlib.MeasureTheory.VectorMeasure.Prod
import WellDefinedOldMathlib.Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import WellDefinedOldMathlib.Mathlib.ModelTheory.Algebra.Ring.Basic
import WellDefinedOldMathlib.Mathlib.ModelTheory.Order
import WellDefinedOldMathlib.Mathlib.NumberTheory.Bernoulli
import WellDefinedOldMathlib.Mathlib.NumberTheory.FactorisationProperties
import WellDefinedOldMathlib.Mathlib.NumberTheory.Harmonic.EulerMascheroni
import WellDefinedOldMathlib.Mathlib.NumberTheory.Height.NumberField
import WellDefinedOldMathlib.Mathlib.NumberTheory.LSeries.DirichletContinuation
import WellDefinedOldMathlib.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import WellDefinedOldMathlib.Mathlib.NumberTheory.LucasLehmer
import WellDefinedOldMathlib.Mathlib.NumberTheory.NumberField.DedekindZeta
import WellDefinedOldMathlib.Mathlib.NumberTheory.NumberField.DirichletDensity
import WellDefinedOldMathlib.Mathlib.NumberTheory.Primorial
import WellDefinedOldMathlib.Mathlib.Order.Height
import WellDefinedOldMathlib.Mathlib.Order.Types.Defs
import WellDefinedOldMathlib.Mathlib.Probability.CDF
import WellDefinedOldMathlib.Mathlib.Probability.CondVar
import WellDefinedOldMathlib.Mathlib.Probability.Decision.Risk.Defs
import WellDefinedOldMathlib.Mathlib.Probability.Distributions.Gaussian.Real
import WellDefinedOldMathlib.Mathlib.Probability.Distributions.Uniform
import WellDefinedOldMathlib.Mathlib.Probability.Moments.CovarianceBilin
import WellDefinedOldMathlib.Mathlib.Probability.ProductMeasure
import WellDefinedOldMathlib.Mathlib.RingTheory.HahnSeries.Summable
import WellDefinedOldMathlib.Mathlib.RingTheory.KrullDimension.Module
import WellDefinedOldMathlib.Mathlib.RingTheory.Nilpotent.Exp
import WellDefinedOldMathlib.Mathlib.Topology.ContinuousMap.Interval
import WellDefinedOldMathlib.Mathlib.Topology.MetricSpace.HausdorffDimension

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
