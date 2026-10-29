module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import all Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Extremal.Basic`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Extremal.Basic` (see `scripts/mirror.py`). The
imports and the `--|` lines (a checklist of the declarations of
`Mathlib.Combinatorics.SimpleGraph.Extremal.Basic`) are generated; everything else is edited by
hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsExtremal.{u_1} {V : Type u_1} [Fintype V] (G : SimpleGraph V)
--|    [DecidableRel G.Adj] (p : SimpleGraph V → Prop) : Prop
--|   `G` is an extremal graph satisfying `p` if `G` has the maximum number of edges of any simple
--|   graph, with fixed vertices, satisfying `p`.
-- total

--| def SimpleGraph.extremalNumber.{u_1} (n : ℕ) {W : Type u_1} (H : SimpleGraph W) : ℕ
--|   The extremal number of a natural number `n` and a simple graph `H` is the maximum number of
--|   edges in a `H`-free simple graph on `n` vertices.
--|
--|   If `H` is contained in all simple graphs on `n` vertices, then this is `0`.
-- Questionable: `0` if `H` is contained in every graph on `n` vertices is
-- documented, though then there is no `H`-free graph whose edges could be counted.
declare_well_defined {W : Type*} (n : ℕ) (H : SimpleGraph W) :
  SimpleGraph.extremalNumber n H if H.Free (⊥ : SimpleGraph (Fin n))

/-! ## Tags of operations not declared in this module -/
