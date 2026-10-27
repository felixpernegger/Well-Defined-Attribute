import FormalConjecturesForMathlib.Combinatorics.Additive.Coset
import WellDefinedMathlibNew.Core
import WellDefinedMathlibNew.Mathlib.Algebra.Homology.EulerCharacteristic
import WellDefinedMathlibNew.Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import WellDefinedMathlibNew.Mathlib.Algebra.Homology.TotalComplex
import WellDefinedMathlibNew.Mathlib.Algebra.Lie.Nilpotent
import WellDefinedMathlibNew.Mathlib.Algebra.Lie.SerreConstruction
import WellDefinedMathlibNew.Mathlib.Algebra.LinearRecurrence
import WellDefinedMathlibNew.Mathlib.Algebra.Module.LinearMap.Index
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Floor.Div
import WellDefinedMathlibNew.Mathlib.Algebra.Order.Ring.StandardPart
import WellDefinedMathlibNew.Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import WellDefinedMathlibNew.Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import WellDefinedMathlibNew.Mathlib.AlgebraicGeometry.Modules.Presheaf
import WellDefinedMathlibNew.Mathlib.AlgebraicGeometry.OrderOfVanishing
import WellDefinedMathlibNew.Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import WellDefinedMathlibNew.Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import WellDefinedMathlibNew.Mathlib.Analysis.Calculus.Gradient.Basic
import WellDefinedMathlibNew.Mathlib.Analysis.Convex.DoublyStochasticMatrix
import WellDefinedMathlibNew.Mathlib.Analysis.InnerProductSpace.LinearPMap
import WellDefinedMathlibNew.Mathlib.Analysis.Meromorphic.TrailingCoefficient
import WellDefinedMathlibNew.Mathlib.Analysis.Normed.Algebra.Logarithm
import WellDefinedMathlibNew.Mathlib.Analysis.RCLike.Inner
import WellDefinedMathlibNew.Mathlib.Analysis.Real.OfDigits
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.Arcosh
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import WellDefinedMathlibNew.Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import WellDefinedMathlibNew.Mathlib.CategoryTheory.Sites.Over
import WellDefinedMathlibNew.Mathlib.Combinatorics.Configuration
import WellDefinedMathlibNew.Mathlib.Combinatorics.Schnirelmann
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Girth
import WellDefinedMathlibNew.Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import WellDefinedMathlibNew.Mathlib.Data.Holor
import WellDefinedMathlibNew.Mathlib.Data.List.Intervals
import WellDefinedMathlibNew.Mathlib.Data.Nat.Fib.Basic
import WellDefinedMathlibNew.Mathlib.Data.Nat.MaxPrimeFac
import WellDefinedMathlibNew.Mathlib.Dynamics.Newton
import WellDefinedMathlibNew.Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import WellDefinedMathlibNew.Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import WellDefinedMathlibNew.Mathlib.Geometry.Manifold.VectorField.LieBracket
import WellDefinedMathlibNew.Mathlib.GroupTheory.Nilpotent
import WellDefinedMathlibNew.Mathlib.GroupTheory.SpecificGroups.Alternating
import WellDefinedMathlibNew.Mathlib.InformationTheory.Hamming
import WellDefinedMathlibNew.Mathlib.InformationTheory.KullbackLeibler.Basic
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.AffineSpace.Dimension
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.Matrix.Permanent
import WellDefinedMathlibNew.Mathlib.LinearAlgebra.RootSystem.Chain
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Function.ConditionalLExpectation
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.CircleAverage
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import WellDefinedMathlibNew.Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import WellDefinedMathlibNew.Mathlib.MeasureTheory.VectorMeasure.Prod
import WellDefinedMathlibNew.Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import WellDefinedMathlibNew.Mathlib.ModelTheory.Algebra.Ring.Basic
import WellDefinedMathlibNew.Mathlib.ModelTheory.Order
import WellDefinedMathlibNew.Mathlib.NumberTheory.Bernoulli
import WellDefinedMathlibNew.Mathlib.NumberTheory.FactorisationProperties
import WellDefinedMathlibNew.Mathlib.NumberTheory.Harmonic.EulerMascheroni
import WellDefinedMathlibNew.Mathlib.NumberTheory.Height.NumberField
import WellDefinedMathlibNew.Mathlib.NumberTheory.LSeries.DirichletContinuation
import WellDefinedMathlibNew.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import WellDefinedMathlibNew.Mathlib.NumberTheory.LucasLehmer
import WellDefinedMathlibNew.Mathlib.NumberTheory.NumberField.DedekindZeta
import WellDefinedMathlibNew.Mathlib.NumberTheory.NumberField.DirichletDensity
import WellDefinedMathlibNew.Mathlib.NumberTheory.Primorial
import WellDefinedMathlibNew.Mathlib.Order.Height
import WellDefinedMathlibNew.Mathlib.Order.Types.Defs
import WellDefinedMathlibNew.Mathlib.Probability.CDF
import WellDefinedMathlibNew.Mathlib.Probability.CondVar
import WellDefinedMathlibNew.Mathlib.Probability.Decision.Risk.Defs
import WellDefinedMathlibNew.Mathlib.Probability.Distributions.Gaussian.Real
import WellDefinedMathlibNew.Mathlib.Probability.Distributions.Uniform
import WellDefinedMathlibNew.Mathlib.Probability.Moments.CovarianceBilin
import WellDefinedMathlibNew.Mathlib.Probability.ProductMeasure
import WellDefinedMathlibNew.Mathlib.RingTheory.HahnSeries.Summable
import WellDefinedMathlibNew.Mathlib.RingTheory.KrullDimension.Module
import WellDefinedMathlibNew.Mathlib.RingTheory.Nilpotent.Exp
import WellDefinedMathlibNew.Mathlib.Topology.ContinuousMap.Interval
import WellDefinedMathlibNew.Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Additive.Coset`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Additive.Coset` (see `new/scripts/mirror.py`).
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
