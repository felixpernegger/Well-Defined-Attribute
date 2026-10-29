module

public import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
import all FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Mathlib.Data.Int.Cast.Lemmas
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament`

Mirror of `FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament` (see
`scripts/mirror.py`). The imports and the `--|` lines (a checklist of the declarations of
`FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def Digraph.IsTournament.{u_1} {V : Type u_1} (G : Digraph V) : Prop
--|   A **tournament** is a directed graph in which every pair of distinct vertices is connected by
--|   exactly one directed edge.
-- total

--| def Digraph.IsOrientation.{u_1} {V : Type u_1} (D : Digraph V) (H : SimpleGraph V) : Prop
--|   An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges are obtained
--|   by directing each edge of `H` in exactly one direction.
-- total

--| instance Digraph.instCoeFunHomForall.{u_1, u_2} {V : Type u_1} {W : Type u_2} (D : Digraph V)
--|    (D' : Digraph W) : CoeFun (D →g D') fun x ↦ V → W

--| instance Digraph.instFintypeHomOfDecidableRelAdj.{u_1, u_2} {V : Type u_1} {W : Type u_2}
--|    [Fintype V] [DecidableEq V] [Fintype W] (D : Digraph V) (D' : Digraph W)
--|    [DecidableRel D.Adj] [DecidableRel D'.Adj] : Fintype (D →g D')

--| def Digraph.homCount.{u_1, u_2} {V : Type u_1} {W : Type u_2} [Fintype V] [DecidableEq V]
--|    [Fintype W] (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj]
--|    [DecidableRel D'.Adj] : ℕ
--|   The number of homomorphisms from a digraph `D` to a digraph `D'`.
-- total

--| def Digraph.homDensity.{u_1, u_2} {V : Type u_1} {W : Type u_2} [Fintype V]
--|    [DecidableEq V] [Fintype W] (D : Digraph V) (D' : Digraph W) [DecidableRel D.Adj]
--|    [DecidableRel D'.Adj] : ℝ
--|   The **homomorphism density** $t_D(D')$ of a digraph $D$ in a digraph $D'$. It is defined as
--|   `#Hom(D, D') / |W|^{|V|}`.
-- `0 / 0` when `W` is empty and `V` is not; for empty `V` it is the honest `1 / 1`.
declare_well_defined {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] (D : Digraph V)
    (D' : Digraph W) [DecidableRel D.Adj] [DecidableRel D'.Adj] :
  Digraph.homDensity D D' if Nonempty V → Nonempty W by
  · rcases isEmpty_or_nonempty V with hV | hV
    · simp [Fintype.card_eq_zero]
    · have := h_wd hV
      exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_pos (α := W)).ne')

/-! ## Tags of operations not declared in this module -/
