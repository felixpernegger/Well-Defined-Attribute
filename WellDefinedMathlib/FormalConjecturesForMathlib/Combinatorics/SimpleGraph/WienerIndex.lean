module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex
import all FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex`

Mirror of `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.SimpleGraph.WienerIndex`) are generated; everything else
is edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def SimpleGraph.wienerIndex.{u_1} {α : Type u_1} [Fintype α] (G : SimpleGraph α) : ℕ
--|   The Wiener index of `G`, which is the sum of distances between all pairs of vertices.
-- Sums `SimpleGraph.dist`, which is the junk `0` for unreachable pairs.
declare_well_defined {α : Type*} [Fintype α] (G : SimpleGraph α) :
  SimpleGraph.wienerIndex G if G.Preconnected by
  · intro x _ u v
    exact h_wd u v

--| def SimpleGraph.computable_wiener.{u_1} {α : Type u_1} [Fintype α] [DecidableEq α]
--|    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ
--|   Computable Wiener index: half the sum of all ordered pairwise distances.
-- Sums `computable_dist` (`= SimpleGraph.dist`), which is the junk `0` for unreachable
-- pairs.
declare_well_defined {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
  SimpleGraph.computable_wiener G if G.Preconnected by
  · intro u _ v _
    exact h_wd u v
  · have hcomm : ∀ a b, G.computable_dist a b = G.computable_dist b a := fun a b => by
      rw [← SimpleGraph.dist_eq_computable, ← SimpleGraph.dist_eq_computable,
        SimpleGraph.dist_comm]
    have hdiag : ∀ a, G.computable_dist a a = 0 := fun a => by
      rw [← SimpleGraph.dist_eq_computable]; simp
    suffices h : (Nat.cast (R := ZMod 2) (∑ u, ∑ v, G.computable_dist u v)) = 0 by
      generalize ∑ u, ∑ v, G.computable_dist u v = n at h
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact Nat.dvd_of_mod_eq_zero h0
      · rw [hn, h1] at h
        push_cast at h
        rw [h2, zero_mul, zero_add] at h
        exact absurd h (by decide)
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p _
      have : ((G.computable_dist p.2 p.1 : ℕ) : ZMod 2) = (G.computable_dist p.1 p.2 : ℕ) := by
        rw [hcomm]
      rw [this, ← two_mul]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, zero_mul]
    · intro p _ hp h
      apply hp
      have : p.1 = p.2 := by simpa using congrArg Prod.fst h.symm
      rw [← this, hdiag]; rfl
    · intro p _; simp
    · intro p _; rfl

/-! ## Tags of operations not declared in this module -/
