module

public import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.Field.Defs
public import WellDefinedMathlib.Mathlib.Combinatorics.SimpleGraph.Finite
public import WellDefinedMathlib.Mathlib.Data.NNRat.Defs

/-!
# Well-definedness tags for `FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament`

The tags that can first be stated in `FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament`
(see `scripts/mirror.py`). The imports and the `--|` lines (the signature and the docstring of the
declaration tagged below them) are generated; everything else is written by hand.
-/

@[expose] public section

open WellDefined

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
