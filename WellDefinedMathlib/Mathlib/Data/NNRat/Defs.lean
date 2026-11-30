module

public import Mathlib.Data.NNRat.Defs
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.Algebra.GroupWithZero.Units.Basic
public import WellDefinedMathlib.Mathlib.Algebra.Order.Group.Unbundled.Abs
public import WellDefinedMathlib.Mathlib.Algebra.Ring.Hom.Defs
public import WellDefinedMathlib.Mathlib.Data.Rat.Init
public import WellDefinedMathlib.Mathlib.Order.Lex
public import WellDefinedMathlib.Mathlib.Order.SymmDiff

/-!
# Well-definedness tags for `Mathlib.Data.NNRat.Defs`

Mirror of `Mathlib.Data.NNRat.Defs` (see `scripts/mirror.py`). The imports and the `--|` lines
(a checklist of the declarations of `Mathlib.Data.NNRat.Defs`) are generated; everything else is
edited by hand. A tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def LibraryNote.specialised_high_priority_simp_lemma : Batteries.Util.LibraryNote
--|   It sometimes happens that a `@[simp]` lemma declared early in the library can be proved by
--|   `simp` using later, more general simp lemmas. In that case, the following reasons might be
--|   arguments for the early lemma to be tagged `@[simp high]` (rather than `@[simp, nolint
--|   simpNF]` or un-`@[simp]`ed):
--|   1. There is a significant portion of the library which needs the early lemma to be available
--|   via `simp` and which doesn't have access to the more general lemmas.
--|   2. The more general lemmas have more complicated typeclass assumptions, causing rewrites with
--|   them to be slower.
-- skip: library note

--| instance instCommSemiringNNRat : CommSemiring ℚ≥0

--| instance instAddCancelCommMonoidNNRat : AddCancelCommMonoid ℚ≥0

--| instance instLinearOrderNNRat : LinearOrder ℚ≥0

--| instance instSubNNRat : Sub ℚ≥0

--| instance NNRat.instOrderBot : OrderBot ℚ≥0

--| def Rat.toNNRat (q : ℚ) : ℚ≥0
--|   Reinterpret a rational number `q` as a non-negative rational number. Returns `0` if `q ≤ 0`.
-- Questionable: `toNNRat q = 0` for `q ≤ 0` is documented: a clamp, as
-- `Real.toNNReal`.
declare_well_defined (q : ℚ) : Rat.toNNRat q if 0 ≤ q

--| def NNRat.gi : GaloisInsertion Rat.toNNRat NNRat.cast
--|   `toNNRat` and `(↑) : ℚ≥0 → ℚ` form a Galois insertion.
-- total

--| def NNRat.coeHom : ℚ≥0 →+* ℚ
--|   Coercion `ℚ≥0 → ℚ` as a `RingHom`.
-- total

--| def Rat.nnabs (x : ℚ) : ℚ≥0
--|   The absolute value on `ℚ` as a map to `ℚ≥0`.
-- total

--| def NNRat.divNat (n d : ℕ) : ℚ≥0
--|   Form the quotient `n / d` where `n d : ℕ`.
--|
--|   See also `Rat.divInt` and `mkRat`.
-- `divNat n 0 = 0` (via `Rat.divInt n 0 = 0`): division by zero. Not documented.
declare_well_defined (n d : ℕ) : NNRat.divNat n d if d ≠ 0

--| def NNRat.numDenCasesOn.{u} {C : ℚ≥0 → Sort u} (q : ℚ≥0)
--|    (H : (n d : ℕ) → d ≠ 0 → n.Coprime d → C (NNRat.divNat n d)) : C q
--|   Define a (dependent) function or prove `∀ r : ℚ, p r` by dealing with nonnegative rational
--|   numbers of the form `n / d` with `d ≠ 0` and `n`, `d` coprime.
-- total

/-! ## Tags of operations not declared in this module -/

-- Questionable: truncated subtraction (`a - b = 0` for `a < b`), as for `ℕ` and `ℝ≥0`.
declare_well_defined (a b : NNRat) : a - b if b ≤ a
