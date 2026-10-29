module

public import Mathlib.Combinatorics.SimpleGraph.Prod
import all Mathlib.Combinatorics.SimpleGraph.Prod
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Well-definedness tags for `Mathlib.Combinatorics.SimpleGraph.Prod`

Mirror of `Mathlib.Combinatorics.SimpleGraph.Prod` (see `scripts/mirror.py`). The imports and
the `--|` lines (a checklist of the declarations of `Mathlib.Combinatorics.SimpleGraph.Prod`) are
generated; everything else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.boxProd.{u_1, u_2} {α : Type u_1} {β : Type u_2} (G : SimpleGraph α)
--|    (H : SimpleGraph β) : SimpleGraph (α × β)
--|   Box product of simple graphs. It relates `(a₁, b)` and `(a₂, b)` if `G` relates `a₁` and `a₂`,
--|   and `(a, b₁)` and `(a, b₂)` if `H` relates `b₁` and `b₂`.
-- total

--| def SimpleGraph.boxProdComm.{u_1, u_2} {α : Type u_1} {β : Type u_2} (G : SimpleGraph α)
--|    (H : SimpleGraph β) : G □ H ≃g H □ G
--|   The box product is commutative up to isomorphism. `Equiv.prodComm` as a graph isomorphism.
-- total

--| def SimpleGraph.boxProdAssoc.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3}
--|    (G : SimpleGraph α) (H : SimpleGraph β) (I : SimpleGraph γ) :
--|    G □ H □ I ≃g G □ (H □ I)
--|   The box product is associative up to isomorphism. `Equiv.prodAssoc` as a graph isomorphism.
-- total

--| def SimpleGraph.boxProdLeft.{u_1, u_2} {α : Type u_1} {β : Type u_2} (G : SimpleGraph α)
--|    (H : SimpleGraph β) (b : β) : G ↪g G □ H
--|   The embedding of `G` into `G □ H` given by `b`.
-- total

--| def SimpleGraph.boxProdRight.{u_1, u_2} {α : Type u_1} {β : Type u_2} (G : SimpleGraph α)
--|    (H : SimpleGraph β) (a : α) : H ↪g G □ H
--|   The embedding of `H` into `G □ H` given by `a`.
-- total

--| def SimpleGraph.Iso.boxProdSumDistrib.{u_4, u_8, u_9} {V : Type u_4} {W₁ : Type u_8}
--|    {W₂ : Type u_9} (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
--|    G □ (H₁ ⊕g H₂) ≃g G □ H₁ ⊕g G □ H₂
--|   The box product distributes over the disjoint sum of graphs.
-- total

--| def SimpleGraph.Iso.sumBoxProdDistrib.{u_5, u_6, u_7} {V₁ : Type u_5} {V₂ : Type u_6}
--|    {W : Type u_7} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (H : SimpleGraph W) :
--|    (G₁ ⊕g G₂) □ H ≃g G₁ □ H ⊕g G₂ □ H
--|   The box product distributes over the disjoint sum of graphs.
-- total

--| def SimpleGraph.Walk.boxProdLeft.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {G : SimpleGraph α} (H : SimpleGraph β) {a₁ a₂ : α} (b : β) :
--|    G.Walk a₁ a₂ → (G □ H).Walk (a₁, b) (a₂, b)
--|   Turn a walk on `G` into a walk on `G □ H`.
-- total

--| def SimpleGraph.Walk.boxProdRight.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    (G : SimpleGraph α) {H : SimpleGraph β} {b₁ b₂ : β} (a : α) :
--|    H.Walk b₁ b₂ → (G □ H).Walk (a, b₁) (a, b₂)
--|   Turn a walk on `H` into a walk on `G □ H`.
-- total

--| def SimpleGraph.Walk.ofBoxProdLeft.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableEq β] [DecidableRel G.Adj]
--|    {x y : α × β} : (G □ H).Walk x y → G.Walk x.1 y.1
--|   Project a walk on `G □ H` to a walk on `G` by discarding the moves in the direction of `H`.
-- total

--| def SimpleGraph.Walk.ofBoxProdRight.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableEq α] [DecidableRel H.Adj]
--|    {x y : α × β} : (G □ H).Walk x y → H.Walk x.2 y.2
--|   Project a walk on `G □ H` to a walk on `H` by discarding the moves in the direction of `G`.
-- total

--| instance SimpleGraph.boxProdFintypeNeighborSet.{u_1, u_2} {α : Type u_1} {β : Type u_2}
--|    {G : SimpleGraph α} {H : SimpleGraph β} (x : α × β) [Fintype ↑(G.neighborSet x.1)]
--|    [Fintype ↑(H.neighborSet x.2)] : Fintype ↑((G □ H).neighborSet x)

/-! ## Tags of operations not declared in this module -/
