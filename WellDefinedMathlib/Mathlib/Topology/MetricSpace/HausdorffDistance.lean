module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import all Mathlib.Topology.MetricSpace.HausdorffDistance
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import WellDefinedMathlib.Mathlib.Data.Nat.Prime.Defs
public import WellDefinedMathlib.Mathlib.Dynamics.PeriodicPts.Defs
public import WellDefinedMathlib.Mathlib.GroupTheory.Coset.Defs
public import WellDefinedMathlib.Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Well-definedness tags for `Mathlib.Topology.MetricSpace.HausdorffDistance`

Mirror of `Mathlib.Topology.MetricSpace.HausdorffDistance` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Topology.MetricSpace.HausdorffDistance`) are generated; everything else is edited by hand.
A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Metric.infEDist.{u} {α : Type u} [PseudoEMetricSpace α] (x : α) (s : Set α) : ENNReal
--|   The minimal edistance of a point to a set
-- An infimum in `ℝ≥0∞`; `⊤` for the empty set is honest.
-- total

--| def Metric.hausdorffEDist.{u_2} {α : Type u_2} [PseudoEMetricSpace α] (s t : Set α) :
--|    ENNReal
--|   The Hausdorff edistance between two sets is the smallest `r` such that each set is contained
--|   in the `r`-neighborhood of the other one
-- A supremum in `ℝ≥0∞`; `⊤` is an honest value.
-- total

--| def Metric.infDist.{u} {α : Type u} [PseudoMetricSpace α] (x : α) (s : Set α) : ℝ
--|   The minimal distance of a point to a set
-- `toReal` of `infEDist x ∅ = ⊤` is the junk `0` (`infDist_empty`), undocumented: the
-- distance to the empty set is `∞`.
declare_well_defined {α : Type*} [PseudoMetricSpace α] (x : α) (s : Set α) :
  Metric.infDist x s if s.Nonempty by
  · exact Metric.infEDist_ne_top h_wd

--| def Metric.infNndist.{u} {α : Type u} [PseudoMetricSpace α] (x : α) (s : Set α) : NNReal
--|   The minimal distance of a point to a set as a `ℝ≥0`
-- `toNNReal` of `infEDist x ∅ = ⊤` is the junk `0` (undocumented), as `infDist`.
declare_well_defined {α : Type*} [PseudoMetricSpace α] (x : α) (s : Set α) :
  Metric.infNndist x s if s.Nonempty by
  · exact Metric.infEDist_ne_top h_wd

--| def Metric.hausdorffDist.{u} {α : Type u} [PseudoMetricSpace α] (s t : Set α) : ℝ
--|   The Hausdorff distance between two sets is the smallest nonnegative `r` such that each set is
--|   included in the `r`-neighborhood of the other. If there is no such `r`, it is defined to be
--|   `0`, arbitrarily.
-- Questionable: the docstring documents `0` "arbitrarily" if there is no such `r`
-- (`hausdorffEDist s t = ⊤`, e.g. unbounded or one empty set), where the honest value is `∞`.
declare_well_defined {α : Type*} [PseudoMetricSpace α] (s t : Set α) :
  Metric.hausdorffDist s t if Metric.hausdorffEDist s t ≠ ⊤

/-! ## Tags of operations not declared in this module -/
