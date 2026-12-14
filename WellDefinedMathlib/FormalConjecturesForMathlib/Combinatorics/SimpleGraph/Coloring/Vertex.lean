module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Algebra.Order.Floor.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Clique
public import WellDefinedMathlib.Mathlib.Data.ENat.Lattice
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Mathlib.Data.PNat.Basic

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex`

The tags that can first be stated in
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex` (see `scripts/mirror.py`).
The imports and the `--|` lines (the signature and the docstring of the declaration tagged below
them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
  · refine ⟨Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet, ?_⟩
    rintro k ⟨c, hc, -⟩
    exact (Nat.card_fin k).symm.le.trans (Nat.card_le_card_of_surjective c hc)

/-! ## Tags of operations not declared in this module -/
