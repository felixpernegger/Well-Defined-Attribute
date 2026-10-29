module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.EdgeColouring
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.HasFiniteRamseyProperty.{u_1, u_2} {U₁ : Type u_1} {U₂ : Type u_2}
--|    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : Prop
--|   The **finite Ramsey property** for the pair $(G_1, G_2)$: for every $n \geq 1$, there exists a
--|   $G_1$-free graph `H` on some vertex type in `Type` (universe 0) such that every `n`-edge-
--|   colouring of `H` contains a monochromatic copy of `G_2`.
-- total

--| def SimpleGraph.HasCountableRamseyEscape.{u_1, u_2} {U₁ : Type u_1} {U₂ : Type u_2}
--|    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : Prop
--|   The **countable Ramsey escape property** for the pair $(G_1, G_2)$: every $G_1$-free graph `H`
--|   on a `Type`-valued vertex type has a countable edge-colouring in which every colour class is
--|   $G_2$-free.
-- total

--| def SimpleGraph.IsErdosHajnalExceptional.{u_1, u_2} {U₁ : Type u_1} {U₂ : Type u_2}
--|    (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) : Prop
--|   A pair $(G_1, G_2)$ is **Erdős–Hajnal exceptional** if it has both the finite Ramsey property
--|   and the countable Ramsey escape property.
-- total

--| def SimpleGraph.graphRamsey.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Fintype α]
--|    [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) : ℕ
--|   The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n` such that
--|   every 2-coloring of the edges of the complete graph on `n` vertices contains a copy of `G` in
--|   the first color or a copy of `H` in the second color.
--|
--|   A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
--|   first color) and its complement `Cᶜ` (the edges of the second color).
-- `sInf` of a nonempty set of `ℕ` (finite Ramsey theorem).
-- total

--| def SimpleGraph.diagonalGraphRamsey.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) :
--|    ℕ
--|   The diagonal graph Ramsey number `R(G, G)`.
-- total

--| def SimpleGraph.classicalRamsey (k l : ℕ) : ℕ
--|   The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`.
-- total

--| def SimpleGraph.diagonalRamsey (k : ℕ) : ℕ
--|   The diagonal classical Ramsey number `R(k) = R(K_k, K_k)`.
-- total

--| def SimpleGraph.IsRamseySizeLinear.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) :
--|    Prop
--|   A graph `G` is **Ramsey size linear** if there exists a constant `c > 0` such that for all
--|   graphs `H` with `m` edges and no isolated vertices, the Ramsey number satisfies `R(G, H) ≤ c ·
--|   m`.
--|
--|   Note that this is about the (vertex) Ramsey number `graphRamsey G H`, not the size Ramsey
--|   number `sizeRamsey G H`.
-- total

/-! ## Tags of operations not declared in this module -/
