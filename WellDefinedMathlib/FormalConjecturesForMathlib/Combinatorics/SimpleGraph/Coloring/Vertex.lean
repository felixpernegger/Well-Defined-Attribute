module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Algebra.Notation.Indicator
public import WellDefinedMathlib.Mathlib.Algebra.Order.Round
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex`) are generated; everything
else is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.IsCriticalEdges.{u_1} {V : Type u_1} (G : SimpleGraph V)
--|    (edges : Set (Sym2 V)) : Prop
--|   A set of edges is critical if deleting them reduces the chromatic number.
-- total

--| def SimpleGraph.IsCriticalEdge.{u_1} {V : Type u_1} (G : SimpleGraph V) (e : Sym2 V) :
--|    Prop
--|   An edge is critical if deleting it reduces the chromatic number.
-- total

--| def SimpleGraph.Subgraph.IsCriticalVerts.{u_1} {V : Type u_1} {G : SimpleGraph V}
--|    (verts : Set V) (G' : G.Subgraph) : Prop
--|   A set of vertices is critical if deleting them reduces the chromatic number.
-- total

--| def SimpleGraph.Subgraph.IsCriticalVertex.{u_1} {V : Type u_1} {G : SimpleGraph V} (v : V)
--|    (G' : G.Subgraph) : Prop
--|   A vertex is critical if deleting it reduces the chromatic number.
-- total

--| def SimpleGraph.IsCritical.{u_1} {V : Type u_1} (G : SimpleGraph V) (k : ℕ) : Prop
--|   A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`, and deleting
--|   any single vertex reduces the chromatic number.
-- total

--| def SimpleGraph.Cocolorable.{u_1} {V : Type u_1} (G : SimpleGraph V) (n : ℕ) : Prop
--|   `G.Cocolorable n` means that the vertices of `G` can be colored with `n` colors so that each
--|   color class induces either an independent set or a complete graph.
-- total

--| def SimpleGraph.cochromaticNumber.{u_1} {V : Type u_1} (G : SimpleGraph V) : ℕ∞
--|   The cochromatic number of a graph is the minimal number of colors needed to color its vertices
--|   so that each color class induces either an independent set or a complete graph. This is `⊤`
--|   (infinity) iff `G` isn't cocolorable with finitely many colors.
--|
--|   If `G` is cocolorable, then `ENat.toNat G.cochromaticNumber` is the `ℕ`-valued cochromatic
--|   number.
-- `⨅` in `ℕ∞`: `⊤` if not finitely cocolorable, as documented.
-- total

--| def SimpleGraph.chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal.{u}
--|   The chromatic cardinal is the minimal number of colors need to color it. In contrast to
--|   `chromaticNumber`, which assigns `⊤ : ℕ∞` to all non-finitely colorable graphs, this
--|   definition returns a `Cardinal` and can therefore distinguish between different infinite
--|   chromatic numbers.
-- `sInf` of a nonempty set of cardinals (`V` itself colours `G`).
-- total

--| def SimpleGraph.indepNumK.{u_1} {V : Type u_1} (G : SimpleGraph V) (k : ℕ) : ℕ
--|   The maximum size of the union of k finite independent sets.
-- `sSup` in `ℕ`: `0` if `G` has arbitrarily large independent sets and `k ≠ 0` (then the
-- sizes of unions are unbounded). If independent sets are bounded, they are all finite and the
-- `sSup` is the honest maximum.
declare_well_defined {V : Type*} (G : SimpleGraph V) (k : ℕ) :
  G.indepNumK k if k ≠ 0 → BddAbove {n | ∃ s, G.IsNIndepSet n s} by
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    obtain ⟨B, hB⟩ := h_wd hk.ne'
    refine Set.finite_iUnion fun i => ?_
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := hB ⟨t, Set.Pairwise.mono hts (h i), htc⟩
    omega
  · exact ⟨0, fun _ => ∅, fun _ => by simp, by simp⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, by rintro _ ⟨f, -, rfl⟩; simp [Set.eq_empty_of_isEmpty]⟩
    obtain ⟨B, hB⟩ := h_wd hk.ne'
    have key : ∀ s : Set V, G.IsIndepSet s → s.Finite ∧ s.ncard ≤ B := by
      intro s hs
      have hfin : s.Finite := by
        by_contra hinf
        obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
        have := hB ⟨t, Set.Pairwise.mono hts hs, htc⟩
        omega
      refine ⟨hfin, ?_⟩
      rw [Set.ncard_eq_toFinset_card s hfin]
      exact hB ⟨hfin.toFinset, by simpa using hs, rfl⟩
    refine ⟨k * B, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    classical
    have hU : ⋃ i, f i = ↑(Finset.univ.biUnion fun i => (key _ (hf i)).1.toFinset) := by
      ext; simp
    rw [hU, Set.ncard_coe_finset]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ i, ((key _ (hf i)).1.toFinset).card ≤ ∑ _i : Fin k, B :=
          Finset.sum_le_sum fun i _ => by
            rw [← Set.ncard_eq_toFinset_card _ (key _ (hf i)).1]; exact (key _ (hf i)).2
      _ = k * B := by simp

--| def SimpleGraph.CDSColorable.{u_2} {α : Type u_2} [Fintype α] (G : SimpleGraph α) : Prop
--|   A finite graph is CDS-colorable if it has a proper coloring by natural numbers such that for
--|   all `k > 0`, the number of vertices with color `< k` equals the maximum size of the union of
--|   `k` independent sets.
-- total

--| def SimpleGraph.IsRainbow.{u_4, u_5, u_6} {α : Type u_4} {V : Type u_5} {K : Type u_6}
--|    {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G) (c : G.EdgeLabeling K) : Prop
--|   A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
--|   edges of `H` to edges of `G` with distinct labels.
-- total

--| def SimpleGraph.antiRamseyNum.{u_4} {α : Type u_4} [Fintype α] (H : SimpleGraph α)
--|    (n : ℕ) : ℕ
--|   The anti-Ramsey number $\mathrm{AR}(n, H)$: the maximum number of colors in an edge coloring
--|   of $K_n$ (that is, a labeling of the edges of $K_n$ using every color) that contains no
--|   rainbow copy of $H$, i.e. no injective homomorphism (copy) of $H$ whose edges all receive
--|   different colors.
-- `sSup` in `ℕ` (bounded by the number of edges of `K_n`): the set of admissible colour counts
-- is empty, giving the junk `0`, exactly when `H` has at most one edge and fits into `K_n`
-- (then every copy of `H` is rainbow).
declare_well_defined {α : Type*} [Fintype α] (H : SimpleGraph α) (n : ℕ) :
  H.antiRamseyNum n if 1 < H.edgeSet.ncard ∨ n < Fintype.card α by
  · exact Set.toFinite _
  · rcases h_wd with h | h
    · by_cases hE : Nonempty (⊤ : SimpleGraph (Fin n)).edgeSet
      · refine ⟨1, fun _ => 0, fun j => ?_, fun f hf => ?_⟩
        · obtain ⟨e⟩ := hE
          exact ⟨e, Subsingleton.elim _ _⟩
        · obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff).1 h
          exact hab (congrArg Subtype.val (@hf ⟨a, ha⟩ ⟨b, hb⟩ rfl))
      · refine ⟨0, fun e => (hE ⟨e⟩).elim, fun j => j.elim0, fun f _ => ?_⟩
        obtain ⟨e⟩ : Nonempty H.edgeSet := (Set.nonempty_of_ncard_ne_zero (by omega)).to_subtype
        exact hE ⟨f.toHom.mapEdgeSet e⟩
    · refine ⟨Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet,
        (fun e => Finite.equivFin (⊤ : SimpleGraph (Fin n)).edgeSet e),
        (Finite.equivFin (⊤ : SimpleGraph (Fin n)).edgeSet).surjective, fun f _ => ?_⟩
      have := Fintype.card_le_of_injective f.toHom f.injective
      simp at this
      omega
  · refine ⟨Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet, ?_⟩
    rintro k ⟨c, hc, -⟩
    exact (Nat.card_fin k).symm.le.trans (Nat.card_le_card_of_surjective c hc)

/-! ## Tags of operations not declared in this module -/
