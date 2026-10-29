module

public import FormalConjecturesForMathlib.Combinatorics.SetTheory.PartitionRelation
import all FormalConjecturesForMathlib.Combinatorics.SetTheory.PartitionRelation
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.SetTheory.Ordinal.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SetTheory.PartitionRelation`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SetTheory.PartitionRelation` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SetTheory.PartitionRelation`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Combinatorics.cardinalPartitionRel.{u} (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
--|    (ν : γ.ToType → Cardinal.{u}) : Prop
--|   `cardinalPartitionRel μ r γ ν` asserts the multicolor $r$-uniform partition relation $$\mu \to
--|   (\nu_\alpha)_{\alpha < \gamma}^r.$$
--|
--|   It states: for every type `A` with `#A = μ` and every coloring `col` of the $r$-element finite
--|   subsets of `A` by `γ.ToType` (the colors indexed by ordinals less than `γ`), there exists a
--|   color `i : γ.ToType` and a homogeneous subset `H : Set A` with `#H = ν i` such that every
--|   $r$-element subset of `H` receives color `i`.
--|   …
-- total

/-! ## Tags of operations not declared in this module -/
