module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import all Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Analysis.SpecialFunctions.Pow.Real
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.GroupTheory.Perm.Sign

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Triangle.Removal`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Triangle.Removal` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.Triangle.Removal`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.triangleRemovalBound (ε : ℝ) : ℝ
--|   An explicit form for the constant in the triangle removal lemma.
--|
--|   Note that this depends on `SzemerediRegularity.bound`, which is a tower-type exponential. This
--|   means `triangleRemovalBound` is in practice absolutely tiny.
--|
--|   This definition is meant to be used for small values of `ε`, and in particular is junk for
--|   values of `ε` greater than or equal to `1`. The junk value is chosen to be positive, so that
--|   `0 < ε → 0 < triangleRemovalBound ε` regardless of whether `ε < 1` or not.
-- (For `ε ≤ 0` the value is `≤ 0`; the docstring does not call that junk, so only `ε < 1` is
-- required.)
-- trusted: false obligation, the body divides by `ε`, `ε ≠ 0` does not follow from `ε < 1`
declare_well_defined trusted (ε : ℝ) : SimpleGraph.triangleRemovalBound ε if ε < 1

/-! ## Tags of operations not declared in this module -/
